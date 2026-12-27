import SFT.Invariance.MarkedData

/-!
# The recursion with given data

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 13 and 18.

For the buildings with a marked sphere the data of the pieces below and above the sphere are those of two given perturbations. Only the data of the block are constructed.

* **`exists_perturbationData_given`**: the recursion over the keys, with given data on a set `N` of keys, and with an additional condition `P` on the new data.
* **`IsGood.of_ne`**: the data of a perturbation satisfy the conditions for the keys `(below, b)`, `(above, b)`.
* **`exists_markedData_of_step`**: the recursion for the buildings with a marked sphere. The step has to be done for the keys `(block, b)` only.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation StrongPolyfoldBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 1. The recursion -/

/-- **The recursion with given data.** On the set `N` of keys the data `𝒟₀` are given; they satisfy the conditions (I1)–(I6) in every family which agrees with `𝒟₀` on `N`. For the other keys which are not empty the step is assumed, with a condition `P` on the data of the key; the step may use `P` for the earlier keys.
Then there are data for all keys, with the given ones on `N` and with `P` off `N`. -/
theorem exists_perturbationData_given {K : Type} [DataKeys δ K] (hc : ModuliCompact δ) {R : CRRep δ} (N : Set K) (𝒟₀ : K → ClassData δ) (P : K → ClassData δ → Prop) (h0 : ∀ a ∈ N, DataKeys.IsEmpty (δ := δ) a → 𝒟₀ a = ClassData.empty)
    (hN : ∀ 𝒟 : K → ClassData δ, (∀ a ∈ N, 𝒟 a = 𝒟₀ a) → ∀ a ∈ N, ¬ DataKeys.IsEmpty (δ := δ) a → IsGood R stdRho 𝒟 a)
    (hstep : ∀ (𝒟 : K → ClassData δ) (a : K), a ∉ N → ¬ DataKeys.IsEmpty (δ := δ) a → EarlierGood R stdRho 𝒟 a → (∀ b ∈ N, 𝒟 b = 𝒟₀ b) → (∀ b ∉ N, ¬ DataKeys.IsEmpty (δ := δ) b → DataKeys.Lt δ b a → P b (𝒟 b)) → ∃ D : ClassData δ, StepData R stdRho 𝒟 a D ∧ P a D) :
    ∃ 𝒟 : K → ClassData δ, PerturbationData R 𝒟 ∧ (∀ a ∈ N, 𝒟 a = 𝒟₀ a) ∧ ∀ a ∉ N, ¬ DataKeys.IsEmpty (δ := δ) a → P a (𝒟 a) := by
  classical
  let x₀ : K → ClassData δ := fun a => if a ∈ N then 𝒟₀ a else ClassData.empty
  have e1 : ∀ a ∈ N, x₀ a = 𝒟₀ a := fun a ha => if_pos ha
  have e2 : ∀ a, DataKeys.IsEmpty (δ := δ) a → x₀ a = ClassData.empty := fun a ha => by
    by_cases h : a ∈ N
    · exact (e1 a h).trans (h0 a h ha)
    · exact if_neg h
  refine (exists_recursion (DataKeys.lt_wf (δ := δ)) (N ∪ {b : K | DataKeys.IsEmpty (δ := δ) b}) x₀ (fun 𝒟 a => IsGood R stdRho 𝒟 a ∧ P a (𝒟 a)) ?_ ?_ fun _ _ _ => DataKeys.Lt.trans).elim fun 𝒟 ⟨h1, h2⟩ => ?_
  · exact fun 𝒟 𝒟' a _ g0 g0' he hlt h => ⟨h.1.congr hc (fun b hb => (g0 b (.inr hb)).trans (e2 b hb)) (fun b hb => (g0' b (.inr hb)).trans (e2 b hb)) he hlt, he ▸ h.2⟩
  · intro 𝒟 a ha g0 h
    have ha1 : a ∉ N := fun h => ha (.inl h)
    have ha2 : ¬ DataKeys.IsEmpty (δ := δ) a := fun h => ha (.inr h)
    have h3 : ∀ b ∈ N, 𝒟 b = 𝒟₀ b := fun b hb => (g0 b (.inl hb)).trans (e1 b hb)
    have h4 : EarlierGood R stdRho 𝒟 a := ⟨fun b hb => (g0 b (.inr hb)).trans (e2 b hb), fun b hb hba => by
      by_cases h5 : b ∈ N
      · exact hN 𝒟 h3 b h5 hb
      · exact (h b (fun h' => h'.elim h5 hb) hba).1⟩
    obtain ⟨D, hD, hP⟩ := hstep 𝒟 a ha1 ha2 h4 h3 fun b hb hb' hba => (h b (fun h' => h'.elim hb hb') hba).2
    refine ⟨Function.update 𝒟 a D, fun b hb => Function.update_of_ne hb _ _, ?_, ?_⟩
    · convert hD.isGood hc h4 ha2
    · rw [Function.update_self]; exact hP
  · have h3 : ∀ a ∈ N, 𝒟 a = 𝒟₀ a := fun a ha => (h1 a (.inl ha)).trans (e1 a ha)
    refine ⟨𝒟, ⟨fun a ha => (h1 a (.inr ha)).trans (e2 a ha), fun a ha => ?_⟩, h3, fun a ha ha' => (h2 a (fun h => h.elim ha ha')).2⟩
    by_cases h : a ∈ N
    · exact hN 𝒟 h3 a h ha
    · exact (h2 a (fun h' => h'.elim h ha)).1

/-! ## 2. The keys below and above the sphere -/

/-- **One of the sets of (EB)** for a key which has the same buildings. -/
def EBSet.congrKey {K K' : Type} (I : DataKeys δ K) (I' : DataKeys δ K') {R : CRRep δ} {Λ : FormSpace δ → ℚ≥0} {Up : Set (BldSpace δ)} {a : K} {a' : K'} (h : ∀ y : Building H 3 (δ.δ 0).δ, I'.Mem a' y → I.Mem a y) (C : EBSet R Λ Up a) : EBSet R Λ Up a' :=
  { C with visible := fun c y h1 h2 h3 => C.visible c y h1 h2 (h y h3) }

/-- A position away from the marked sphere: the set of the buildings with the key `(p, b)` is the class `b`. -/
theorem memSet_of_ne {p : Position} (hp : p ≠ .block) (b : BClass H) : (markedDataKeys δ).memSet (p, b) = classSet δ b :=
  inter_eq_right.2 fun _ _ h => absurd h hp

section Transfer

variable {R : CRRep δ} {ρ : EndStraightening H}

/-- **The conditions for the keys below and above the marked sphere** are those for the classes. -/
theorem IsGood.of_ne {p : Position} (hp : p ≠ .block) {𝒟₀ : BClass H → ClassData δ} {b : BClass H} (h : IsGood R ρ 𝒟₀ b) {𝒟 : Position × BClass H → ClassData δ} (e : ∀ b, 𝒟 (p, b) = 𝒟₀ b) : letI := markedDataKeys δ; IsGood R ρ 𝒟 (p, b) := by
  let := markedDataKeys δ
  obtain rfl : 𝒟₀ = fun b => 𝒟 (p, b) := funext fun b => (e b).symm
  have hf : DataKeys.free (δ := δ) ((p, b) : Position × BClass H) → b.IsConn := fun h => h.resolve_left hp
  have hm : ∀ α : Building H 3 (δ.δ 0).δ, DataKeys.Mem ((p, b) : Position × BClass H) α ↔ α.cls = b := fun α => ⟨fun h => h.2, fun h => ⟨fun h => absurd h hp, h⟩⟩
  have hP : prodSols 𝒟 ((p, b) : Position × BClass H) = prodSols (fun b => 𝒟 (p, b)) b := by
    ext q
    rcases p with _ | _ | _
    case block => exact absurd rfl hp
    all_goals exact exists_congr fun α => and_congr_right fun _ => and_congr (hm α) (and_congr (imp_congr ⟨hf, .inr⟩ Iff.rfl) Iff.rfl)
  rcases p with _ | _ | _
  case block => exact absurd rfl hp
  all_goals exact
    { isOpen_U := h.isOpen_U
      isOpen_Up := h.isOpen_Up
      sub := h.sub
      sub_class := h.sub_class.trans (memSet_of_ne hp b).symm.subset
      multi := h.multi
      hol := fun α h1 h2 => h.hol α h1 ((hm α).1 h2)
      height := h.height
      generalPos := h.generalPos
      compact := h.compact
      sols_conn := fun h1 => (h.sols_conn (hf h1)).trans hP.symm
      sols_not := fun h1 => (h.sols_not fun h2 => h1 (.inr h2)).trans hP.symm
      collar := fun p t hp => h.collar p t (hP ▸ hp)
      blind := fun h1 => by
        obtain ⟨k, C, h2, h3⟩ := h.blind (hf h1)
        exact ⟨k, fun j => (C j).congrKey (dataKeysClass δ) (markedDataKeys δ) (fun y h4 => (hm y).1 h4), h2, h3⟩
      disc := fun h1 => h.disc (hf h1)
      coherent := fun h1 p t hp => h.coherent (hf h1) p t (hP ▸ hp)
      product := fun α h1 h2 => h.product α h1 fun h3 => h2 (.inr h3) }

end Transfer

/-! ## 3. The recursion for the buildings with a marked sphere -/

/-- **There is no perturbation on the marked sphere**: over `U'` every form of positive weight is `0` on the components with marked points. -/
def ClassData.SphereVanish (D : ClassData δ) : Prop := ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ D.Up → ∀ e : α.Forms, 0 < D.Λ (formClass α e) → SphereZero e

theorem ClassData.sphereVanish_empty : (ClassData.empty : ClassData δ).SphereVanish := fun _ h => h.elim

/-- **The data for the buildings with a marked sphere**, with the data `𝒟₀` of a perturbation below the sphere and the data `𝒟₁` of a perturbation above it, from the step for the keys `(block, b)`. In the step the data of the earlier blocks do not perturb on the marked sphere, and the new data have to satisfy the same condition. -/
theorem exists_markedData_of_step (hc : ModuliCompact δ) {R : CRRep δ} {𝒟₀ 𝒟₁ : BClass H → ClassData δ} (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁)
    (hstep : letI := markedDataKeys δ; ∀ (𝒟 : Position × BClass H → ClassData δ) (b : BClass H), ¬ DataKeys.IsEmpty (δ := δ) ((Position.block, b) : Position × BClass H) → EarlierGood R stdRho 𝒟 (.block, b) →
      (∀ b', DataKeys.Lt δ ((Position.block, b') : Position × BClass H) (.block, b) → (𝒟 (.block, b')).SphereVanish) → ∃ D : ClassData δ, StepData R stdRho 𝒟 (.block, b) D ∧ D.SphereVanish) :
    ∃ 𝒟 : Position × BClass H → ClassData δ, MarkedData R 𝒟₀ 𝒟₁ 𝒟 := by
  let := markedDataKeys δ
  let 𝒟' : Position × BClass H → ClassData δ := fun a => match a.1 with
    | .below => 𝒟₀ a.2
    | .block => ClassData.empty
    | .above => 𝒟₁ a.2
  refine (exists_perturbationData_given (K := Position × BClass H) hc (R := R) {a | a.1 ≠ .block} 𝒟' (fun _ D => D.SphereVanish) ?_ ?_ ?_).elim fun 𝒟 ⟨h1, h2, h3⟩ => ?_
  · rintro ⟨_ | _ | _, b⟩ ha he
    · exact h₀.empty b he
    · exact absurd rfl ha
    · exact h₁.empty b he
  · rintro 𝒟 hD ⟨_ | _ | _, b⟩ ha he
    · exact (h₀.good b he).of_ne (by simp) fun b => hD (.below, b) (by simp)
    · exact absurd rfl ha
    · exact (h₁.good b he).of_ne (by simp) fun b => hD (.above, b) (by simp)
  · rintro 𝒟 ⟨_ | _ | _, b⟩ ha he hE hD hP
    · exact absurd (by simp) ha
    · refine hstep 𝒟 b he hE fun b' hlt => ?_
      by_cases hb' : DataKeys.IsEmpty (δ := δ) ((Position.block, b') : Position × BClass H)
      · rw [hE.1 _ hb']; exact ClassData.sphereVanish_empty
      · exact hP (.block, b') (by simp) hb' hlt
    · exact absurd (by simp) ha
  · refine ⟨𝒟, h1, fun b => h2 (.below, b) (by simp), fun b => h2 (.above, b) (by simp), fun b => ?_⟩
    by_cases hb : DataKeys.IsEmpty (δ := δ) ((Position.block, b) : Position × BClass H)
    · rw [h1.empty _ hb]; exact ClassData.sphereVanish_empty
    · exact h3 (.block, b) (by simp) hb

end SFT
