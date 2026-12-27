import SFT.Orientation.PathRead

/-!
# Independent sections along a path

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Lemmas 6.6.4 and 6.6.5.

Let `s₁, …, s_k` be the sc⁺-sections along a path `y` which make `T_q ⊕ φ_q` onto, `φ_q(λ) = Σ λᵢ sᵢ(q, y(q))`. A subset of the sections whose values at the parameter `q₀` are a basis of the span of all values at `q₀` has the same property for `q` near `q₀`.

* `SubspaceFamily.eventually_map_eq_top`: a linear map to `ℝᵐ` which is onto on one member of a continuous family of subspaces is onto on the members nearby.
* **`IsStabKernels.exists_subfamily`**: for every selection of the sections with `T ⊕ φ` onto at `q₀` the kernels are a continuous family near `q₀`. **`IsStabKernels.exists_independent`**: there is a selection with independent values.
* **`exists_stab_of_independent`**: if `T ⊕ φ` is onto and `φ` is injective, there is a continuous linear map `π` to a space `ℝᵐ` such that `(φ, π)` stabilizes `T`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint GWMemoir

noncomputable section

namespace SFT.Orientation

/-! ## 1. Linear algebra -/

theorem SubspaceFamily.eventually_map_eq_top {Q W : Type*} [TopologicalSpace Q] [NormedAddCommGroup W] [NormedSpace ℝ W] (Λ : SubspaceFamily Q W) {m : ℕ} (ℓ : W →L[ℝ] (Fin m → ℝ)) {q₀ : Q} (h : (Λ.L q₀).map (ℓ : W →ₗ[ℝ] Fin m → ℝ) = ⊤) :
    ∀ᶠ q in 𝓝 q₀, (Λ.L q).map (ℓ : W →ₗ[ℝ] Fin m → ℝ) = ⊤ := by
  have hlift : ∀ j, ∃ v : Λ.L q₀, ℓ v = Pi.single j 1 := fun j => by
    obtain ⟨v, hv, hv'⟩ := (h ▸ Submodule.mem_top : (Pi.single j 1 : Fin m → ℝ) ∈ (Λ.L q₀).map (ℓ : W →ₗ[ℝ] Fin m → ℝ))
    exact ⟨⟨v, hv⟩, hv'⟩
  choose v hv using hlift
  set η := Λ.frameAt q₀
  have hq₀ : q₀ ∈ η.U := Λ.mem_frameAt q₀
  let w : Fin m → Q → W := fun j q => ∑ i, (η.basis hq₀).repr (v j) i • η.e i q
  have hw₀ : ∀ j, w j q₀ = v j := fun j => by
    have h := congrArg Subtype.val ((η.basis hq₀).sum_repr (v j))
    rw [Submodule.coe_sum] at h
    simp only [Submodule.coe_smul, η.coe_basis hq₀] at h
    exact h
  have hc : ContinuousAt (fun q => fun j => ℓ (w j q)) q₀ := continuousAt_pi.2 fun j => ℓ.continuous.continuousAt.comp ((continuousOn_finsetSum _ fun i _ => continuousOn_const.smul (η.continuousOn i)).continuousAt (η.isOpen.mem_nhds hq₀))
  have l0 : LinearIndependent ℝ fun j => ℓ (w j q₀) := by
    simp only [hw₀, hv]
    exact Pi.linearIndependent_single_one (Fin m) ℝ
  filter_upwards [hc.eventually l0.eventually, η.isOpen.mem_nhds hq₀] with q h1 h2
  refine top_le_iff.1 ?_
  rw [← h1.span_eq_top_of_card_eq_finrank' (by rw [Module.finrank_fin_fun, Fintype.card_fin]), Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact ⟨w j q, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (η.mem q h2 i), rfl⟩

section Stab

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **A stabilization with given `φ`**: `T ⊕ φ` is onto and `φ` injective. The map `π` is given on a space `V` which contains the domain of `T`. -/
theorem exists_stab_of_independent {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (ι : E →L[ℝ] V) (hι : Injective ι) (T : FredholmOp E F) {k : ℕ} (φ : (Fin k → ℝ) →L[ℝ] F) (hs : Surjective (T.1.coprod φ)) (hφ : Injective φ) :
    ∃ (m : ℕ) (π : V →L[ℝ] (Fin m → ℝ)), (⟨φ, π.comp ι⟩ : Stab E F (Fin k → ℝ) (Fin m → ℝ)).Good T := by
  let N := LinearMap.ker ((T.1.coprod φ : E × (Fin k → ℝ) →L[ℝ] F) : E × (Fin k → ℝ) →ₗ[ℝ] F)
  have hN : FiniteDimensional ℝ N := (isFredholm_coprod T.2 φ).finite_ker
  let g : N →ₗ[ℝ] V := (ι : E →ₗ[ℝ] V) ∘ₗ LinearMap.fst ℝ E (Fin k → ℝ) ∘ₗ N.subtype
  have hg : Injective g := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 : v.1.1 = 0 := hι ((show ι v.1.1 = 0 from hv).trans (map_zero ι).symm)
    have h2 : T.1 v.1.1 + φ v.1.2 = 0 := v.2
    rw [h1, map_zero, zero_add] at h2
    exact Subtype.ext (Prod.ext h1 (hφ (h2.trans (map_zero φ).symm)))
  let e : LinearMap.range g ≃L[ℝ] (Fin (finrank ℝ (LinearMap.range g)) → ℝ) := (finBasis ℝ (LinearMap.range g)).equivFunL
  obtain ⟨P, hP⟩ := (LinearMap.range g).exists_isCompl.elim fun _ _ => Submodule.ClosedComplemented.of_finiteDimensional (LinearMap.range g)
  refine ⟨_, (e : LinearMap.range g →L[ℝ] (Fin (finrank ℝ (LinearMap.range g)) → ℝ)).comp P, Stab.good_of_ker hs (fun v hv hv' => ?_) fun w => ?_⟩
  · have h1 : P (g ⟨v, hv⟩) = ⟨g ⟨v, hv⟩, ⟨_, rfl⟩⟩ := hP ⟨g ⟨v, hv⟩, ⟨_, rfl⟩⟩
    have h2 : e (P (g ⟨v, hv⟩)) = 0 := hv'
    rw [h1, map_eq_zero_iff e e.injective] at h2
    exact congrArg Subtype.val (hg ((congrArg Subtype.val h2).trans (map_zero g).symm) : (⟨v, hv⟩ : N) = 0)
  · obtain ⟨n, hn⟩ := (e.symm w).2
    refine ⟨n.1, n.2, ?_⟩
    change e (P (g n)) = w
    rw [hn, hP, e.apply_symm_apply]

end Stab

/-! ## 2. Subfamilies of the sections -/

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-- **Every selection of the sections with `T ⊕ φ` onto at `q₀`** has the property of the stabilized kernels near `q₀`: there is a neighbourhood `N` of `q₀` such that for every continuous map `g` with values in `N` the kernels of the smaller family are a continuous family along `g`. -/
theorem IsStabKernels.exists_subfamily {Q : Type*} [TopologicalSpace Q] {c : StrongBundleChart PX P} {hc : B.IsChart c} {y : Q → X} {hy : ∀ q, y q ∈ c.φ.source} {S : Q → X → Y} {k : ℕ} {s : Fin k → Q → X → Y} {Λ : SubspaceFamily Q (c.φ.model.E 0 × (Fin k → ℝ))}
    (hΛ : IsStabKernels f c hc y hy S s Λ) (hf : B.IsScFredholmSection f) (hs : ∀ q, y q ∈ PX.smoothSet) (q₀ : Q) {m : ℕ} (j : Fin m → Fin k) (hj : Injective j)
    (hsurj : Surjective ((opT hΛ hf hs q₀).1.coprod ((chartPtOf c hc (hy q₀) (hs q₀)).stabPhi (fun l => s (j l) q₀) fun l => hΛ.isSection (j l) q₀))) :
    ∃ N ∈ 𝓝 q₀, ∀ {Q' : Type} [TopologicalSpace Q'] (g : C(Q', Q)), (∀ q', g q' ∈ N) →
      ∃ Λ' : SubspaceFamily Q' (c.φ.model.E 0 × (Fin m → ℝ)), IsStabKernels f c hc (y ∘ g) (fun q => hy (g q)) (S ∘ g) (fun i => s (j i) ∘ g) Λ' := by
  classical
  let I' := {i : Fin k // i ∉ range j}
  let e' := Fintype.equivFin I'
  let ℓ : c.φ.model.E 0 × (Fin k → ℝ) →L[ℝ] (Fin (Fintype.card I') → ℝ) := ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) (e'.symm i).1).comp (ContinuousLinearMap.snd ℝ _ _)
  have hℓ : ∀ v : c.φ.model.E 0 × (Fin k → ℝ), ℓ v = 0 ↔ ∀ i ∉ range j, v.2 i = 0 := fun v => by
    constructor
    · intro h i hi
      have := congrFun h (e' ⟨i, hi⟩)
      change v.2 (e'.symm (e' ⟨i, hi⟩)).1 = 0 at this
      rwa [e'.symm_apply_apply] at this
    · exact fun h => funext fun i => h _ (e'.symm i).2
  -- a point of the kernel at `q`
  have hmem : ∀ q (v : (chartPtOf c hc (hy q) (hs q)).T) (μ : Fin k → ℝ), (v.1, μ) ∈ Λ.L q ↔ (opT hΛ hf hs q).1 v + (chartPtOf c hc (hy q) (hs q)).stabPhi (fun i => s i q) (fun i => hΛ.isSection i q) μ = 0 := fun q v μ => by
    rw [(hΛ.spec q rfl (hy q) _ (exists_lift_of_smooth c (hy q) (hs q)).choose_spec (opT hΛ hf hs q).1 (fun _ => rfl) ((chartPtOf c hc (hy q) (hs q)).stabPhi (fun i => s i q) fun i => hΛ.isSection i q) fun μ => ChartPoint.coe_stabPhi _ _ _ μ).2]
    constructor
    · rintro ⟨w, hw, hw'⟩
      obtain rfl : w = (v, μ) := Prod.ext (Subtype.ext (congrArg (fun z : c.φ.model.E 0 × (Fin k → ℝ) => z.1) hw')) (congrArg (fun z : c.φ.model.E 0 × (Fin k → ℝ) => z.2) hw')
      exact hw
    · exact fun h => ⟨(v, μ), h, rfl⟩
  let P₀ := chartPtOf c hc (hy q₀) (hs q₀)
  let Φ₀ := P₀.stabPhi (fun i => s i q₀) fun i => hΛ.isSection i q₀
  have hφ1 : ∀ r : Fin k, ((Φ₀ (Pi.single r 1)).1 : c.F 0) = c.principal (s r q₀) (c.φ (y q₀)) := fun r => by
    rw [ChartPoint.coe_stabPhi, Finset.sum_eq_single r (fun x _ hx => by rw [Pi.single_eq_of_ne hx, zero_smul]) (fun hx => absurd (Finset.mem_univ r) hx), Pi.single_eq_same, one_smul]; rfl
  have h0 : (Λ.L q₀).map (ℓ : c.φ.model.E 0 × (Fin k → ℝ) →ₗ[ℝ] (Fin (Fintype.card I') → ℝ)) = ⊤ := by
    refine top_le_iff.1 ?_
    rw [← (Pi.basisFun ℝ (Fin (Fintype.card I'))).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨⟨u, b⟩, hb⟩ := hsurj (Φ₀ (Pi.single (e'.symm i).1 1))
    let μ : Fin k → ℝ := Pi.single (e'.symm i).1 1 - ∑ l, b l • Pi.single (j l) 1
    refine ⟨((-u : P₀.T).1, μ), (hmem q₀ (-u) μ).2 ?_, ?_⟩
    · have h1 : Φ₀ (∑ l, b l • Pi.single (j l) 1) = P₀.stabPhi (fun l => s (j l) q₀) (fun l => hΛ.isSection (j l) q₀) b := by
        refine Subtype.ext ?_
        rw [map_sum]
        simp only [map_smul]
        rw [AddSubmonoidClass.coe_finsetSum, ChartPoint.coe_stabPhi]
        exact Finset.sum_congr rfl fun l _ => congrArg (fun z : c.F 0 => b l • z) (hφ1 (j l))
      have hb' : (opT hΛ hf hs q₀).1 u + P₀.stabPhi (fun l => s (j l) q₀) (fun l => hΛ.isSection (j l) q₀) b = Φ₀ (Pi.single (e'.symm i).1 1) := hb
      change (opT hΛ hf hs q₀).1 (-u) + Φ₀ μ = 0
      rw [map_neg, map_sub, h1, ← hb']; abel
    · refine funext fun i' => ?_
      change μ (e'.symm i').1 = Pi.basisFun ℝ _ i i'
      have h2 : ∀ l, (Pi.single (j l) 1 : Fin k → ℝ) (e'.symm i').1 = 0 := fun l => Pi.single_eq_of_ne (fun h => (e'.symm i').2 ⟨l, h.symm⟩) _
      simp only [μ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, h2, smul_zero, Finset.sum_const_zero, sub_zero, Pi.basisFun_apply]
      by_cases h : i' = i
      · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne fun h3 => h (e'.symm.injective (Subtype.ext h3))]
  refine ⟨_, SubspaceFamily.eventually_map_eq_top Λ ℓ h0, fun {Q'} _ g hg => ?_⟩
  obtain ⟨Λ₁, h1⟩ := (Λ.comp g).exists_inf_ker ℓ hg
  let M : c.φ.model.E 0 × (Fin k → ℝ) →L[ℝ] c.φ.model.E 0 × (Fin m → ℝ) := (ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) (j i))
  have hM : ∀ v v' : c.φ.model.E 0 × (Fin k → ℝ), ℓ v = 0 → ℓ v' = 0 → M v = M v' → v = v' := fun v v' h2 h3 h4 => by
    refine Prod.ext (congrArg (fun z : c.φ.model.E 0 × (Fin m → ℝ) => z.1) h4) (funext fun i => ?_)
    by_cases hi : i ∈ range j
    · obtain ⟨l, rfl⟩ := hi
      exact congrFun (congrArg (fun z : c.φ.model.E 0 × (Fin m → ℝ) => z.2) h4) l
    · rw [(hℓ v).1 h2 i hi, (hℓ v').1 h3 i hi]
  obtain ⟨Λ', h2⟩ := Λ₁.exists_map (fun _ => M) (M.continuous.comp continuous_snd) fun q v hv v' hv' h => by
    rw [h1] at hv hv'
    exact hM v v' hv.2 hv'.2 h
  refine ⟨Λ', fun q => hΛ.isScPlusSection (g q), fun q => hΛ.zero (g q), fun i q => hΛ.isSection (j i) (g q), fun q => hΛ.exists_lift (g q), ?_⟩
  rintro q x hx hxc z hz T hT φ hφ
  -- the map of all sections
  let Φ : (Fin k → ℝ) →L[ℝ] ↥(chartPt c hc hxc z hz).K := (chartPt c hc hxc z hz).stabPhi (fun i => s i (g q)) fun i => hΛ.isSection i (g q)
  have hΦ : ∀ μ, (Φ μ : c.F 0) = ∑ i, μ i • c.principal (s i (g q)) (c.φ x) := fun μ => ChartPoint.coe_stabPhi _ _ _ μ
  obtain ⟨k1, k2⟩ := hΛ.spec (g q) hx hxc z hz T hT Φ hΦ
  have hE : ∀ μ : Fin k → ℝ, (∀ i ∉ range j, μ i = 0) → φ (fun l => μ (j l)) = Φ μ := fun μ hμ => by
    refine Subtype.ext ?_
    rw [hφ, hΦ]
    refine (Finset.sum_of_injOn j hj.injOn (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun i _ hi => ?_) fun l _ => rfl)
    rw [hμ i (fun ⟨l, hl⟩ => hi ⟨l, Finset.mem_coe.2 (Finset.mem_univ l), hl⟩), zero_smul]
  have hker : ∀ (v : (chartPt c hc hxc z hz).T) (μ : Fin k → ℝ), ((v : c.φ.model.E 0), μ) ∈ Λ.L (g q) ↔ T v + Φ μ = 0 := fun v μ => by
    rw [k2]
    constructor
    · rintro ⟨w, hw, hw'⟩
      obtain rfl : w = (v, μ) := Prod.ext (Subtype.ext (congrArg (fun z : c.φ.model.E 0 × (Fin k → ℝ) => z.1) hw')) (congrArg (fun z : c.φ.model.E 0 × (Fin k → ℝ) => z.2) hw')
      exact hw
    · exact fun h => ⟨(v, μ), h, rfl⟩
  constructor
  · intro η
    obtain ⟨⟨v, μ⟩, hv⟩ := k1 η
    obtain ⟨⟨v', μ'⟩, hv', hμ⟩ := (hg q ▸ Submodule.mem_top : ℓ (0, μ) ∈ (Λ.L (g q)).map (ℓ : c.φ.model.E 0 × (Fin k → ℝ) →ₗ[ℝ] (Fin (Fintype.card I') → ℝ)))
    have hvT : ∃ u : (chartPt c hc hxc z hz).T, (u : c.φ.model.E 0) = v' := by
      have h3 : (v', μ') ∈ Λ.L (g q) := hv'
      rw [k2] at h3
      obtain ⟨w, -, hw⟩ := h3
      exact ⟨w.1, congrArg Prod.fst hw⟩
    obtain ⟨u, rfl⟩ := hvT
    have h3 := (hker u μ').1 hv'
    have h4 : ∀ i ∉ range j, (μ - μ') i = 0 := by
      refine (hℓ ((0 : c.φ.model.E 0), μ - μ')).1 ?_
      refine funext fun i => ?_
      have := congrFun hμ i
      change μ' _ = μ _ at this
      change μ _ - μ' _ = 0
      rw [this, sub_self]
    refine ⟨(v - u, fun l => (μ - μ') (j l)), ?_⟩
    change T (v - u) + φ (fun l => (μ - μ') (j l)) = η
    rw [hE _ h4, map_sub, map_sub, sub_add_sub_comm, h3, sub_zero]
    exact hv
  · rw [h2, h1]
    ext ⟨v, μ⟩
    constructor
    · rintro ⟨⟨v', μ'⟩, ⟨h3, h4⟩, h5⟩
      have h3' : (v', μ') ∈ Λ.L (g q) := h3
      have h6 := h3'
      rw [k2] at h6
      obtain ⟨w, -, hw⟩ := h6
      obtain rfl : (w.1 : c.φ.model.E 0) = v' := congrArg Prod.fst hw
      obtain rfl : (w.1 : c.φ.model.E 0) = v := congrArg Prod.fst h5
      obtain rfl : (fun l => μ' (j l)) = μ := congrArg Prod.snd h5
      refine ⟨(w.1, fun l => μ' (j l)), ?_, rfl⟩
      change T w.1 + φ (fun l => μ' (j l)) = 0
      rw [hE μ' ((hℓ _).1 h4)]
      exact (hker w.1 μ').1 h3'
    · rintro ⟨w, hw, hw'⟩
      obtain rfl : (w.1 : c.φ.model.E 0) = v := congrArg Prod.fst hw'
      obtain rfl : w.2 = μ := congrArg Prod.snd hw'
      let μ' : Fin k → ℝ := extend j w.2 0
      have h3 : ∀ i ∉ range j, μ' i = 0 := fun i hi => extend_apply' _ _ _ hi
      have h4 : (fun l => μ' (j l)) = w.2 := funext fun l => hj.extend_apply _ _ _
      refine ⟨((w.1 : c.φ.model.E 0), μ'), ⟨(hker w.1 μ').2 ?_, (hℓ _).2 h3⟩, Prod.ext rfl h4⟩
      rw [← hE μ' h3, h4]; exact hw

/-- **Sections with independent values at `q₀`** have the property of the stabilized kernels near `q₀`. -/
theorem IsStabKernels.exists_independent {Q : Type*} [TopologicalSpace Q] {c : StrongBundleChart PX P} {hc : B.IsChart c} {y : Q → X} {hy : ∀ q, y q ∈ c.φ.source} {S : Q → X → Y} {k : ℕ} {s : Fin k → Q → X → Y} {Λ : SubspaceFamily Q (c.φ.model.E 0 × (Fin k → ℝ))}
    (hΛ : IsStabKernels f c hc y hy S s Λ) (hf : B.IsScFredholmSection f) (hs : ∀ q, y q ∈ PX.smoothSet) (q₀ : Q) :
    ∃ (m : ℕ) (j : Fin m → Fin k), (LinearIndependent ℝ fun i => c.principal (s (j i) q₀) (c.φ (y q₀))) ∧ ∃ N ∈ 𝓝 q₀, ∀ {Q' : Type} [TopologicalSpace Q'] (g : C(Q', Q)), (∀ q', g q' ∈ N) →
      ∃ Λ' : SubspaceFamily Q' (c.φ.model.E 0 × (Fin m → ℝ)), IsStabKernels f c hc (y ∘ g) (fun q => hy (g q)) (S ∘ g) (fun i => s (j i) ∘ g) Λ' := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℝ fun i => c.principal (s i q₀) (c.φ (y q₀))
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  let eκ := Fintype.equivFin κ
  let j : Fin (Fintype.card κ) → Fin k := a ∘ eκ.symm
  have hj : Injective j := ha.comp eκ.symm.injective
  refine ⟨_, j, hli.comp eκ.symm eκ.symm.injective, IsStabKernels.exists_subfamily hΛ hf hs q₀ j hj fun η => ?_⟩
  let P₀ := chartPtOf c hc (hy q₀) (hs q₀)
  let Φ₀ := P₀.stabPhi (fun i => s i q₀) fun i => hΛ.isSection i q₀
  have hsp' : ∀ i, c.principal (s i q₀) (c.φ (y q₀)) ∈ Submodule.span ℝ (range fun l => c.principal (s (j l) q₀) (c.φ (y q₀))) := fun i => by
    have e1 : range (fun l => c.principal (s (j l) q₀) (c.φ (y q₀))) = range ((fun i => c.principal (s i q₀) (c.φ (y q₀))) ∘ a) := (eκ.symm.surjective.range_comp ((fun i => c.principal (s i q₀) (c.φ (y q₀))) ∘ a))
    rw [e1, hsp]; exact Submodule.subset_span ⟨_, rfl⟩
  obtain ⟨⟨u, μ⟩, h1⟩ := surj_opT hΛ hf hs q₀ η
  have h2 : ∀ w : c.F 0, w = ∑ i, μ i • c.principal (s i q₀) (c.φ (y q₀)) → w ∈ Submodule.span ℝ (range fun l => c.principal (s (j l) q₀) (c.φ (y q₀))) := by
    rintro _ rfl; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hsp' i)
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (h2 _ (ChartPoint.coe_stabPhi P₀ _ _ μ))
  refine ⟨(u, b), Eq.trans ?_ h1⟩
  exact congrArg (fun z => (opT hΛ hf hs q₀).1 u + z) (Subtype.ext ((ChartPoint.coe_stabPhi P₀ _ _ b).trans hb))

end SFT.Orientation
