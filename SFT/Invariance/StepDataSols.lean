import SFT.Perturbation.InductionStepProof

/-!
# The data of a class, with all solutions over the larger set and with given discs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18.

* **`exists_stepData_sols`**: for a free key, let `Λ` be a functor in general position over an open set `U⁺`, with compact solutions, and let `d` be a field of discs near the solutions which is coherent at the products of solutions. Then there are data with `U⁺`, `Λ` and `d`, whose solutions are all the solutions over `U⁺`. In `exists_stepData` the discs are constructed, and the statement does not say which solutions over `U⁺` belong to the data.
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

open NodedSurface SFT.Perturbation StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

variable {R : CRRep δ} {K' : Type} [DataKeys δ K'] {𝒟 : K' → ClassData δ} {a : K'}

/-- **The data of a free key with given discs**, whose solutions are all the solutions over `U⁺`. The set `U` of `exists_stepData` is enlarged by the buildings with one floor near the solutions; at these buildings the conditions on `U` are those on the number of floors and on the large depths. -/
theorem exists_stepData_sols (I : StepStatements K' R) (hc : ModuliCompact δ) (h : EarlierGood R stdRho 𝒟 a) (ha : ¬ DataKeys.IsEmpty (δ := δ) a) (hca : DataKeys.free (δ := δ) a)
    {Up : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (hUp : IsOpen Up) (hUa : Up ⊆ DataKeys.memSet a) (hΛ : (ebClass R).IsOver (R.over Up) (pullΛ R Λ))
    (hol : ∀ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic → DataKeys.Mem a α → buildingClass δ α ∈ Up) (hgp : ∀ x, R.g x ∈ Up → 0 < pullΛ R Λ (R.F x) → IsInGeneralPositionAt R.F (pullΛ R Λ) x)
    {d : DiscFam δ} (hK : IsCompact (ClassData.sols ⟨Up, Up, Λ, d⟩))
    (hs : ∀ α : Building H 3 (δ.δ 0).δ, 1 ≤ α.data.top → ∀ s : ℝ, (buildingClass δ α, s) ∈ ClassData.sols ⟨Up, Up, Λ, d⟩ ↔ (buildingClass δ α, s) ∈ prodSols 𝒟 a)
    (hcol : ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a → IsCollar stdRho 𝒟 a p Λ ∧ HasNeckRep R Λ (buildingClass δ p))
    (hd : ∃ V, IsDiscField V d ∧ ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ Prod.fst '' ClassData.sols ⟨Up, Up, Λ, d⟩ → α ∈ V)
    (hcoh : ∀ (p : Building H 3 (δ.δ 0).δ) (t : ℝ), (buildingClass δ p, t) ∈ prodSols 𝒟 a → IsCoherent stdRho 𝒟 a p d) :
    ∃ D : ClassData δ, StepData R stdRho 𝒟 a D ∧ D.Up = Up ∧ D.Λ = Λ ∧ D.d = d ∧ D.sols = ClassData.sols ⟨Up, Up, Λ, d⟩ := by
  obtain ⟨⟨U, Up', Λ', d'⟩, hD, e1, e2⟩ := exists_stepData I hc h ha hUp hUa hΛ hol hgp hK (fun α ht s => hs α (ht hca) s) hcol
  obtain rfl : Up' = Up := e1
  obtain rfl : Λ' = Λ := e2
  set 𝒦 : Set (BldSpace δ × ℝ) := ClassData.sols ⟨Up', Up', Λ', d⟩ with h𝒦
  have hKU : Prod.fst '' 𝒦 ⊆ Up' := by rintro _ ⟨q, hq, rfl⟩; exact hq.1
  -- the products of solutions lie in `U`
  have hP : ∀ q ∈ prodSols 𝒟 a, q.1 ∈ U := fun q hq => by
    rw [← hD.sols_conn hca] at hq
    exact hq.1.1
  have hP' : ∀ q ∈ 𝒦, 1 ≤ floors δ q.1 → q ∈ prodSols 𝒟 a := by
    rintro ⟨z, t⟩ hq ht
    obtain ⟨p, rfl⟩ := exists_buildingClass z
    exact (hs p ht t).1 hq
  -- the large depths
  obtain ⟨U₁, u1, u2, u3, k, C, c1, c2⟩ := endBlind_of_hasNeckRep hUp hUa (hK.image continuous_fst) hKU fun z hz => by
    by_cases h0 : floors δ z = 0
    · exact hasNeckRep_of_interior hΛ (hKU hz) (hUa (hKU hz)) hca h0
    · obtain ⟨⟨z, t⟩, hq, rfl⟩ := hz
      obtain ⟨p, rfl⟩ := exists_buildingClass z
      exact (hcol p t (hP' _ hq (Nat.one_le_iff_ne_zero.2 h0))).2
  let U₂ : Set (BldSpace δ) := U₁ ∩ (U ∪ {z | floors δ z ≤ 0})
  have hU₂ : IsOpen U₂ := u1.inter (hD.isOpen_U.union (isOpen_floors_le 0))
  have hKf : Prod.fst '' 𝒦 ⊆ U₂ := by
    rintro _ ⟨q, hq, rfl⟩
    refine ⟨u2 ⟨q, hq, rfl⟩, ?_⟩
    rcases Nat.eq_zero_or_pos (floors δ q.1) with h0 | h0
    · exact .inr h0.le
    · exact .inl (hP q (hP' q hq h0))
  have hsub : U₂ ⊆ Up' := fun z hz => u3 hz.1
  have hf : ∀ α : Building H 3 (δ.δ 0).δ, buildingClass δ α ∈ U₂ → 1 ≤ α.data.top → buildingClass δ α ∈ U := fun α hα ht => hα.2.resolve_right fun h0 => absurd (ht.trans h0) (Nat.not_succ_le_zero 0)
  have e : ClassData.sols ⟨U₂, Up', Λ', d⟩ = 𝒦 := Subset.antisymm (fun q hq => ⟨hsub hq.1, hq.2⟩) fun q hq => ⟨hKf (mem_image_of_mem _ hq), hq.2⟩
  refine ⟨⟨U₂, Up', Λ', d⟩, ?_, rfl, rfl, rfl, e⟩
  constructor
  case isOpen_U => exact hU₂
  case isOpen_Up => exact hUp
  case sub => exact hsub
  case sub_class => exact hUa
  case multi => exact hΛ
  case hol =>
    intro α hα hαa
    have h1 : (buildingClass δ α, (0 : ℝ)) ∈ 𝒦 := by
      obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
      obtain ⟨e, he⟩ := ((ebClass R).hasRepNear (hΛ.2 x (show R.g x ∈ Up' by rw [hx]; exact hol α hα hαa))).exists_pos
      obtain ⟨β, e', h4⟩ := exists_formClass (R.S.Γ (R.S.A.E.toEpGroupoid.π (e : R.S.A.W)))
      have h5 : buildingClass δ β = buildingClass δ α := by
        rw [← hx, ← formBase_formClass β e', h4, formBase_Γ, show R.S.A.P (e : R.S.A.W) = x from e.2]
      obtain ⟨f⟩ := buildingClass_eq.1 h5
      refine ClassData.mem_sols.2 ⟨hol α hα hαa, ⟨le_rfl, zero_le_one⟩, f.actCLE e', by rw [formClass_iso, h4]; exact he, ?_⟩
      rw [zero_smul]
      exact Building.cr_eq_zero_iff.2 hα
    exact hKf ⟨_, h1, rfl⟩
  case height =>
    intro α hα
    rcases Nat.eq_zero_or_pos α.data.top with h0 | h0
    · have h1 : DataKeys.Mem a α := (DataKeys.mem_memSet a α).1 (hUa (hsub hα))
      exact DataKeys.le_ht a α h1 fun c => (DataKeys.piece_iso a α h1 hca h0 c).1.symm ▸ ha
    · exact hD.height α (hf α hα h0)
  case generalPos => exact fun x hx hpos => hgp x (hsub hx) hpos
  case compact => rw [e]; exact hK
  case sols_conn =>
    intro _
    rw [e]
    refine Subset.antisymm (fun q hq => hP' q hq.1 hq.2) fun q hq => ?_
    obtain ⟨p, h1, h2, h3, h4⟩ := id hq
    obtain ⟨z, t⟩ := q
    obtain rfl : buildingClass δ p = z := h1
    exact ⟨(hs p (h3 hca) t).2 hq, h3 hca⟩
  case sols_not => exact fun h => absurd hca h
  case collar => exact fun p t hp => (hcol p t hp).1
  case blind =>
    intro _
    refine ⟨k, C, fun j => ?_, fun z hz => c2 hz.1⟩
    rw [e]
    exact c1 j
  case disc => intro _; rw [e]; exact hd
  case coherent => exact fun _ => hcoh
  case product => exact fun α hα ht => hD.product α (hf α hα (ht hca)) ht

end SFT
