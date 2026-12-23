/-!
# Redwood authority preservation: a CONDITIONAL framework theorem

Written by Claude (Sonnet 5.5) at AiProphet13's request, 2026-12-09.
Core Lean 4 only (no Mathlib).  No `sorry`, no user axioms: the end of the file prints the axioms used.

WHAT THIS FILE PROVES
  If six named hypotheses hold, the authority invariant holds in every reachable state.
  The hypotheses ARE the security content.  Nothing here shows that any real system satisfies them.

WHAT IT ALSO PROVES (so the hypotheses cannot be waved through)
  * IRREDUNDANCY (called "necessity" in the first draft; an independent skeptic rightly objected): for each hypothesis
    there is a system in which ONLY that hypothesis fails and the invariant is violated.  So none of the six can be
    dropped from THIS theorem.  It does NOT show that every secure system must satisfy each one.
  * CONSISTENCY (called "non-vacuity" in the first draft): there is a system in which ALL six hold.  A system that
    admits nothing also satisfies all six (`brick_hyp`), so this shows the hypotheses are not contradictory, not that a
    usable design meets them.  The "old key alone suffices" system shows a label-only invariant holding while control
    is taken; the label is a constant function, so that part is true by construction: it illustrates the point, it
    does not prove it.
  * A deterministic form of the impossibility principle (bottom of the file); the quantitative form is RedwoodTV.lean.
  * THE CORE: the six hypotheses compress to three clauses (`Core`): the start is invariant; every step out of an
    invariant state is approved by some credential the adversary does not control; an uncontrolled credential approves
    only steps that keep an invariant state invariant.  `preservation_of_core` is the plain reference-monitor
    induction.  Read the main theorem as a DECOMPOSITION of that inductive step (a checklist of obligations: H2 and H3
    are checkable in code, H1 and the structure behind H4 are procedures, H5 and the adversary set are assumptions
    about the world), not as new security content.

NOT MODELLED (limitations; some could invalidate the conclusion for a real system)
  * what is signed: `approved c s s'` presupposes that the signed bytes identify the transition exactly (an injective
    encoding that the verifier recomputes); if two transitions share an encoding H5 can fail for every honest signer;
  * liveness (a system that admits nothing satisfies all six hypotheses) and lock-out after losing a key;
  * crashes, retries, restores and concurrency (steps are atomic by definition) and the timing of rotation;
  * adaptive corruption (B is fixed in advance; the adaptive version makes H4 and H5 state-indexed);
  * per-class quorums (migrate, recover and govern are one step kind) and any quantitative bound.

MODEL (deliberately small; every simplification is a limitation)
  * Static corruption: `B` is the set of credentials the adversary controls, fixed in advance.
  * One kind of authority-changing step stands for migrate / recover / govern.
  * `approved c s s'` abstracts a valid cryptographic approval by credential `c`; H5 packages "signatures cannot be
    forged" AND "an uncorrupted approver only approves legitimate changes".
  * `legit` is the SPECIFICATION of which changes are legitimate; somebody must state it independently of the keys.
  * `inv` is abstract; the intended reading is  recorded authority = legitimate authority  (Rec = Leg)  and the
    registry is well formed.  Nothing about liveness (not being locked out) is modelled.
-/

set_option autoImplicit false

namespace Redwood

/-- A set of credentials, written as a predicate. -/
abbrev CSet (Cred : Type) : Type := Cred → Prop

/-- A system: states, credentials, and what the verifier enforces. -/
structure System (Cred State : Type) where
  /-- which credential sets the registry in state `s` accepts as sufficient to change authority -/
  quorum   : State → CSet Cred → Prop
  /-- the SPECIFICATION: which authority changes are legitimate -/
  legit    : State → State → Prop
  /-- what the verifier actually admits -/
  admitted : State → State → Prop
  /-- credential `c` produced a valid approval of the change `s -> s'` -/
  approved : Cred → State → State → Prop
  /-- EVERY way the state can change: admitted steps and anything else (a backdoor, a restore, a second path) -/
  next     : State → State → Prop
  /-- the authority invariant (recorded authority = legitimate authority, registry well formed) -/
  inv      : State → Prop
  /-- the starting state -/
  init     : State

/-- States reachable by any change at all. -/
inductive Reach {Cred State : Type} (S : System Cred State) : State → Prop
  | init : Reach S S.init
  | step {s s' : State} : Reach S s → S.next s s' → Reach S s'

section Hyps
variable {Cred State : Type} (S : System Cred State) (B : CSet Cred)

/-- H1 HONEST ENROLMENT: the starting state already satisfies the invariant.
    (Hybrid signatures do NOT give this: after a legacy-key-only migration the "hybrid" keys are the attacker's.) -/
def HEnrol : Prop := S.inv S.init

/-- H2 COMPLETE MEDIATION: no state change except through the verifier's admission
    (no backdoor, no unauthenticated restore, no second path; atomic effect). -/
def HMediation : Prop := ∀ s s', S.next s s' → S.admitted s s'

/-- H3 ADMISSION NEEDS A FULL QUORUM OF APPROVALS, as recorded in the CURRENT state
    (the verifier really checks; no fail-open, no empty-signature acceptance, no skipped verification). -/
def HAdmission : Prop := ∀ s s', S.admitted s s' → ∃ Q, S.quorum s Q ∧ ∀ c, Q c → S.approved c s s'

/-- H4 QUORUM STRUCTURE (Q \ B is non-empty): in any invariant state, every sufficient quorum contains a credential
    the adversary does not control.  With a global classical break, B contains every classical credential, so every
    quorum must contain a non-classical one.  The verifier cannot know B: this is a design assumption. -/
def HQuorum : Prop := ∀ s, S.inv s → ∀ Q, S.quorum s Q → ∃ c, Q c ∧ ¬ B c

/-- H5 HONEST APPROVERS: an uncontrolled credential approves only legitimate changes
    (signatures unforgeable AND the approver really checks what it signs: no blind signing, no confused display). -/
def HHonest : Prop := ∀ c s s', ¬ B c → S.approved c s s' → S.legit s s'

/-- H6 SPECIFICATION CLOSURE: a legitimate change from an invariant state leads to an invariant state
    (the specification itself preserves Rec = Leg and the quorum structure). -/
def HClosure : Prop := ∀ s s', S.inv s → S.legit s s' → S.inv s'

/-- All six hypotheses. -/
structure Hyp : Prop where
  enrol     : HEnrol S
  mediation : HMediation S
  admission : HAdmission S
  quorumOk  : HQuorum S B
  honest    : HHonest S B
  closure   : HClosure S

end Hyps

/-- Admission soundness: in an invariant state, whatever the verifier admits is legitimate. -/
theorem admission_sound {Cred State : Type} {S : System Cred State} {B : CSet Cred}
    (h : Hyp S B) {s s' : State} (hi : S.inv s) (ha : S.admitted s s') : S.legit s s' := by
  obtain ⟨Q, hq, hall⟩ := h.admission s s' ha
  obtain ⟨c, hc, hnc⟩ := h.quorumOk s hi Q hq
  exact h.honest c s s' hnc (hall c hc)

/-- AUTHORITY PRESERVATION: under H1 to H6 the invariant holds in every reachable state. -/
theorem preservation {Cred State : Type} {S : System Cred State} {B : CSet Cred}
    (h : Hyp S B) : ∀ s, Reach S s → S.inv s := by
  intro s hs
  induction hs with
  | init => exact h.enrol
  | step _ hn ih => exact h.closure _ _ ih (admission_sound h ih (h.mediation _ _ hn))

/-- The three clauses the six hypotheses actually use (the reference-monitor argument). -/
structure Core {Cred State : Type} (S : System Cred State) (B : CSet Cred) : Prop where
  /-- the start is invariant -/
  c1 : S.inv S.init
  /-- every step out of an invariant state is approved by some credential the adversary does not control -/
  c2 : ∀ s s', S.inv s → S.next s s' → ∃ c, ¬ B c ∧ S.approved c s s'
  /-- an uncontrolled credential approves only steps that keep an invariant state invariant -/
  c3 : ∀ c s s', ¬ B c → S.approved c s s' → S.inv s → S.inv s'

/-- H1 to H6 imply the three-clause core. -/
theorem core_of_hyp {Cred State : Type} {S : System Cred State} {B : CSet Cred}
    (h : Hyp S B) : Core S B := by
  refine ⟨h.enrol, ?_, ?_⟩
  · intro s s' hi hn
    obtain ⟨Q, hq, hall⟩ := h.admission s s' (h.mediation s s' hn)
    obtain ⟨c, hc, hnc⟩ := h.quorumOk s hi Q hq
    exact ⟨c, hnc, hall c hc⟩
  · intro c s s' hnc hap hi
    exact h.closure s s' hi (h.honest c s s' hnc hap)

/-- The plain induction from the core. -/
theorem preservation_of_core {Cred State : Type} {S : System Cred State} {B : CSet Cred}
    (h : Core S B) : ∀ s, Reach S s → S.inv s := by
  intro s hs
  induction hs with
  | init => exact h.c1
  | step _ hn ih =>
    obtain ⟨c, hnc, hap⟩ := h.c2 _ _ ih hn
    exact h.c3 c _ _ hnc hap ih

/-- A system that admits nothing satisfies all six hypotheses for EVERY adversary set, including "everybody is
    corrupted": the hypotheses are about safety only, and a dead system is safe. -/
def brick : System Unit Bool :=
  { quorum := fun _ _ => False, legit := fun s s' => s = s', admitted := fun _ _ => False,
    approved := fun _ _ _ => False, next := fun _ _ => False, inv := fun s => s = true, init := true }

theorem brick_hyp (B : CSet Unit) : Hyp brick B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro _ _ h; exact h
  · intro _ _ h; exact h.elim
  · intro _ _ Q hQ; exact hQ.elim
  · intro _ _ _ _ h; exact h.elim
  · intro s s' hi hl; subst hl; exact hi

theorem brick_hyp_everyone_corrupted : Hyp brick (fun _ => True) := brick_hyp _

/-- Contrapositive: a reachable violation means at least one of the six hypotheses fails. -/
theorem violation_refutes_hyp {Cred State : Type} {S : System Cred State} {B : CSet Cred}
    (hv : ∃ s, Reach S s ∧ ¬ S.inv s) : ¬ Hyp S B := by
  intro h
  obtain ⟨s, hs, hn⟩ := hv
  exact hn (preservation h s hs)

/-! ## IRREDUNDANCY: no hypothesis can be dropped from this theorem.

In every system below the other five hypotheses are PROVED, the named one is PROVED to fail, and a state violating
the invariant is PROVED reachable.  The two-state world is `Bool`: `true` = authority is as legitimate, `false` =
control has been taken.  The single credential is `Unit`. -/

/-- The standard two-state skeleton; each necessity system overrides some fields. -/
def base : System Unit Bool :=
  { quorum := fun _ Q => Q (), legit := fun s s' => s = s', admitted := fun _ _ => True,
    approved := fun _ _ _ => True, next := fun _ _ => True, inv := fun s => s = true, init := true }

/-- H1 fails (the start is already compromised): hybrid keys enrolled by the attacker. -/
def sysEnrol : System Unit Bool :=
  { base with admitted := fun _ _ => False, approved := fun _ _ _ => False, next := fun _ _ => False, init := false }

theorem enrol_irredundant :
    ∃ (S : System Unit Bool) (B : CSet Unit),
      ¬ HEnrol S ∧ HMediation S ∧ HAdmission S ∧ HQuorum S B ∧ HHonest S B ∧ HClosure S ∧
      ∃ s, Reach S s ∧ ¬ S.inv s := by
  refine ⟨sysEnrol, fun _ => False, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro _ _ h; exact h
  · intro _ _ h; exact h.elim
  · intro _ _ Q hQ; exact ⟨(), hQ, fun h => h⟩
  · intro _ _ _ _ h; exact h.elim
  · intro s s' hi hl; subst hl; exact hi
  · exact ⟨false, Reach.init, by intro h; cases h⟩

/-- H2 fails (a second path exists: a backdoor, a restore, a replayed state). -/
def sysMed : System Unit Bool :=
  { base with admitted := fun _ _ => False, approved := fun _ _ _ => False }

theorem mediation_irredundant :
    ∃ (S : System Unit Bool) (B : CSet Unit),
      HEnrol S ∧ ¬ HMediation S ∧ HAdmission S ∧ HQuorum S B ∧ HHonest S B ∧ HClosure S ∧
      ∃ s, Reach S s ∧ ¬ S.inv s := by
  refine ⟨sysMed, fun _ => False, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro h; exact (h true false trivial).elim
  · intro _ _ h; exact h.elim
  · intro _ _ Q hQ; exact ⟨(), hQ, fun h => h⟩
  · intro _ _ _ _ h; exact h.elim
  · intro s s' hi hl; subst hl; exact hi
  · exact ⟨false, Reach.step Reach.init trivial, by intro h; cases h⟩

/-- H3 fails (the verifier admits with no approvals at all: fail-open, empty signature, skipped verification). -/
def sysAdm : System Unit Bool :=
  { base with approved := fun _ _ _ => False }

theorem admission_irredundant :
    ∃ (S : System Unit Bool) (B : CSet Unit),
      HEnrol S ∧ HMediation S ∧ ¬ HAdmission S ∧ HQuorum S B ∧ HHonest S B ∧ HClosure S ∧
      ∃ s, Reach S s ∧ ¬ S.inv s := by
  refine ⟨sysAdm, fun _ => False, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro _ _ _; trivial
  · intro h
    obtain ⟨Q, hq, hall⟩ := h true false trivial
    exact hall () hq
  · intro _ _ Q hQ; exact ⟨(), hQ, fun h => h⟩
  · intro _ _ _ _ h; exact h.elim
  · intro s s' hi hl; subst hl; exact hi
  · exact ⟨false, Reach.step Reach.init trivial, by intro h; cases h⟩

/-- H4 fails (every credential in the quorum is controlled by the adversary: the legacy key alone suffices and it is
    broken, or a global classical break). -/
def sysQuorum : System Unit Bool := base

theorem quorum_irredundant :
    ∃ (S : System Unit Bool) (B : CSet Unit),
      HEnrol S ∧ HMediation S ∧ HAdmission S ∧ ¬ HQuorum S B ∧ HHonest S B ∧ HClosure S ∧
      ∃ s, Reach S s ∧ ¬ S.inv s := by
  refine ⟨sysQuorum, fun _ => True, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro _ _ _; trivial
  · intro _ _ _; exact ⟨fun _ => True, trivial, fun _ _ => trivial⟩
  · intro h
    obtain ⟨c, _, hnc⟩ := h true rfl (fun _ => True) trivial
    exact hnc trivial
  · intro _ _ _ hnc _; exact absurd trivial hnc
  · intro s s' hi hl; subst hl; exact hi
  · exact ⟨false, Reach.step Reach.init trivial, by intro h; cases h⟩

/-- H5 fails (a credential the adversary does NOT control approves an illegitimate change: blind signing, a confused
    display, a rubber-stamp approver). -/
def sysHonest : System Unit Bool := base

theorem honest_irredundant :
    ∃ (S : System Unit Bool) (B : CSet Unit),
      HEnrol S ∧ HMediation S ∧ HAdmission S ∧ HQuorum S B ∧ ¬ HHonest S B ∧ HClosure S ∧
      ∃ s, Reach S s ∧ ¬ S.inv s := by
  refine ⟨sysHonest, fun _ => False, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro _ _ _; trivial
  · intro _ _ _; exact ⟨fun _ => True, trivial, fun _ _ => trivial⟩
  · intro _ _ Q hQ; exact ⟨(), hQ, fun h => h⟩
  · intro h
    have h2 := h () true false (fun h => h) trivial
    cases h2
  · intro s s' hi hl; subst hl; exact hi
  · exact ⟨false, Reach.step Reach.init trivial, by intro h; cases h⟩

/-- H6 fails (the specification itself allows a change that breaks the invariant: the "authority preservation"
    requirement was written wrongly, or the spec was never written independently of the implementation). -/
def sysClosure : System Unit Bool := { base with legit := fun _ _ => True }

theorem closure_irredundant :
    ∃ (S : System Unit Bool) (B : CSet Unit),
      HEnrol S ∧ HMediation S ∧ HAdmission S ∧ HQuorum S B ∧ HHonest S B ∧ ¬ HClosure S ∧
      ∃ s, Reach S s ∧ ¬ S.inv s := by
  refine ⟨sysClosure, fun _ => False, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact rfl
  · intro _ _ _; trivial
  · intro _ _ _; exact ⟨fun _ => True, trivial, fun _ _ => trivial⟩
  · intro _ _ Q hQ; exact ⟨(), hQ, fun h => h⟩
  · intro _ _ _ _ _; trivial
  · intro h
    have h2 := h true false rfl trivial
    cases h2
  · exact ⟨false, Reach.step Reach.init trivial, by intro h; cases h⟩

/-! ## CONSISTENCY and the old-key-alone takeover (a three-state world with two named credentials) -/

/-- `ok0` = owner in control with the legacy key; `ok1` = owner in control after a legitimate migration;
    `taken` = the adversary is in control. -/
inductive St | ok0 | ok1 | taken
  deriving DecidableEq

/-- `legacy` = the classical key; `rec` = an independent recovery credential enrolled BEFORE the break. -/
inductive K | legacy | recov
  deriving DecidableEq

/-- The account label: identical in every state, including `taken`. -/
def label : St → Nat := fun _ => 7

def legitSt : St → St → Prop := fun s s' => s' = s ∨ (s = St.ok0 ∧ s' = St.ok1)

/-- A quorum design in which BOTH the legacy key and the independent recovery credential must approve.
    The legacy key is broken (it approves anything); the recovery credential approves only legitimate changes. -/
def sysTwoOfTwo : System K St :=
  { quorum := fun _ Q => ∀ c, Q c ↔ (c = K.legacy ∨ c = K.recov)
    legit := legitSt
    admitted := fun s s' => legitSt s s'
    approved := fun c s s' => match c with
      | K.legacy => True
      | K.recov => legitSt s s'
    next := fun s s' => legitSt s s'
    inv := fun s => s ≠ St.taken
    init := St.ok0 }

/-- The adversary controls exactly the legacy key. -/
def brokenLegacy : CSet K := fun c => c = K.legacy

theorem twoOfTwo_hyp : Hyp sysTwoOfTwo brokenLegacy := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro _ _ h; exact h
  · intro s s' ha
    refine ⟨fun c => c = K.legacy ∨ c = K.recov, fun c => Iff.rfl, ?_⟩
    intro c hc
    cases c with
    | legacy => trivial
    | recov => exact ha
  · intro s _ Q hQ
    refine ⟨K.recov, (hQ K.recov).2 (Or.inr rfl), ?_⟩
    intro h; cases h
  · intro c s s' hnc hap
    cases c with
    | legacy => exact absurd rfl hnc
    | recov => exact hap
  · intro s s' hi hl
    rcases hl with h | ⟨_, h⟩
    · subst h; exact hi
    · subst h; intro h; cases h

/-- Hence, in the two-of-two design, control is never taken. -/
theorem twoOfTwo_never_taken : ∀ s, Reach sysTwoOfTwo s → s ≠ St.taken :=
  preservation twoOfTwo_hyp

/-- The broken legacy key alone cannot move the account from `ok0` to `taken`. -/
theorem legacy_alone_cannot_take_over : ¬ sysTwoOfTwo.admitted St.ok0 St.taken := by
  intro h
  rcases h with h | ⟨_, h⟩ <;> cases h

/-- The "old key alone suffices" design: same states, but one broken credential is a whole quorum. -/
def sysOldKeyAlone : System K St :=
  { sysTwoOfTwo with
    quorum := fun _ Q => ∀ c, Q c ↔ c = K.legacy
    admitted := fun _ _ => True
    approved := fun c _ _ => match c with
      | K.legacy => True
      | K.recov => False
    next := fun _ _ => True }

/-- In the old-key-alone design the account label never changes, so a LABEL-ONLY invariant holds in every reachable
    state ... -/
theorem oldKeyAlone_label_invariant : ∀ s, Reach sysOldKeyAlone s → label s = label sysOldKeyAlone.init := by
  intro s _; rfl

/-- ... and yet control is taken. -/
theorem oldKeyAlone_takeover : Reach sysOldKeyAlone St.taken :=
  Reach.step Reach.init trivial

/-- The structural hypothesis H4 is exactly what fails there. -/
theorem oldKeyAlone_not_H4 : ¬ HQuorum sysOldKeyAlone brokenLegacy := by
  intro h
  obtain ⟨c, hc, hnc⟩ := h St.ok0 (by intro e; cases e) (fun c => c = K.legacy) (fun c => Iff.rfl)
  exact hnc hc

/-! ## The impossibility principle, deterministic form

If every piece of evidence the owner can present the attacker can also present, no verifier is both complete for the
owner and sound against the attacker.  (The quantitative form with total-variation distance is in `RedwoodTV.lean`.) -/

theorem no_complete_and_sound {Evid : Type} (ownerEv atkEv : Evid → Prop) (V : Evid → Prop)
    (hImitate : ∀ e, ownerEv e → atkEv e) (hNonempty : ∃ e, ownerEv e) :
    ¬ ((∀ e, ownerEv e → V e) ∧ (∀ e, atkEv e → ¬ V e)) := by
  rintro ⟨hc, hs⟩
  obtain ⟨e, he⟩ := hNonempty
  exact hs e (hImitate e he) (hc e he)

end Redwood

#print axioms Redwood.preservation
#print axioms Redwood.admission_sound
#print axioms Redwood.enrol_irredundant
#print axioms Redwood.mediation_irredundant
#print axioms Redwood.admission_irredundant
#print axioms Redwood.quorum_irredundant
#print axioms Redwood.honest_irredundant
#print axioms Redwood.closure_irredundant
#print axioms Redwood.twoOfTwo_never_taken
#print axioms Redwood.legacy_alone_cannot_take_over
#print axioms Redwood.oldKeyAlone_label_invariant
#print axioms Redwood.oldKeyAlone_takeover
#print axioms Redwood.oldKeyAlone_not_H4
#print axioms Redwood.no_complete_and_sound
#print axioms Redwood.core_of_hyp
#print axioms Redwood.preservation_of_core
#print axioms Redwood.brick_hyp
#print axioms Redwood.brick_hyp_everyone_corrupted
