import SFT.Invariance.BlockSignLaws
import SFT.Invariance.FrameDegPath
import SFT.Invariance.PerturbationInvariance
import SFT.Invariance.SplitGerm
import SFT.Invariance.SplitProduct

/-!
# The count of the blocks of a perturbation is multiplicative

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 17 and 18.3.

Let the perturbation of the buildings with a marked sphere satisfy the product conditions `BlockInv`, let `q₀` be a regular value, and let the signs come from orientations with the sign rule `IsBlockUnion` for `b₁ ⊔ b₂ ⊔ c`.

* `MarkedPerturbation.onto_at_block`: an operator of a branch at a rigid block over `q₀` is onto, and its kernel is mapped onto `T_{q₀} Q`.
* `branchSum_three`: the signed count at `b₁ ⊔ b₂ ⊔ c` is the product of the signed counts at the three parts, from the product along the germ and the relation between the signs.
* `MarkedPerturbation.exists_count_split`: `σ(b₁ ⊔ b₂ ⊔ c) = (-1)^{|N₂||P₁|} σ(b₁ ⊔ c) σ(b₂ ⊔ c) σ(c)`.
* **`isProduct_blockCount`**: with the sign for which `σ(c) = 1`, the count of the rigid blocks satisfies `BlockCount.IsProduct`.

*Not proved here.* The sign rule `IsBlockUnion` is a hypothesis.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle
open ConsistentPerturbation (branchSum)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} {par : orbits H → ZMod 2} {bp : orbits H → Q} {q₀ : Q} {m : ℕ}

/-! ## 1. The operators at a rigid block -/

universe u in
/-- A map which is linear in a chart and injective on the kernel of `L` maps the kernel onto `ℝᵐ`, if the kernel has the dimension `m`. -/
theorem image_kerCarrier_eq_univ {A : SEP.{u}} {x : A.X.PObj.Level 1} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {S : ↥p.T →L[ℝ] ↥p.K} (hr : Reads p L S) {T : A.X.PObj.TangentSpace → EuclideanSpace ℝ (Fin m)}
    {Θ : p.c.φ.model.E 0 →L[ℝ] EuclideanSpace ℝ (Fin m)} (hΘ : ∀ α, A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = A.X.PObj.levelVal 1 x → Θ (chartVec p.c.isChart α) = T α) (hfin : FiniteDimensional ℝ (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)))
    (hk : Module.finrank ℝ (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)) = m) (hi : InjOn T (kerCarrier L)) : Module.finrank ℝ (LinearMap.ker L) = m ∧ T '' kerCarrier L = univ := by
  obtain ⟨κ, hκ⟩ := hr.exists_kerEquiv
  refine ⟨κ.finrank_eq.trans hk, ?_⟩
  let φ : LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := (Θ : _ →ₗ[ℝ] _) ∘ₗ Submodule.subtype _ ∘ₗ Submodule.subtype _
  have hφ : ∀ α, φ (κ α) = T α.1.1 := fun α => (congrArg Θ (hκ α)).trans (hΘ _ (congrArg _ α.1.2))
  have i : Injective φ := fun v w hvw => by
    obtain ⟨α, rfl⟩ := κ.surjective v
    obtain ⟨α', rfl⟩ := κ.surjective w
    rw [hφ, hφ] at hvw
    have h1 := hi ⟨α.1, α.2, rfl⟩ ⟨α'.1, α'.2, rfl⟩ hvw
    rw [Subtype.ext (Subtype.ext h1)]
  have s : Surjective φ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hk.trans finrank_euclideanSpace_fin.symm)).1 i
  refine eq_univ_of_forall fun w => ?_
  obtain ⟨v, rfl⟩ := s w
  obtain ⟨α, rfl⟩ := κ.surjective v
  exact ⟨α.1.1, ⟨α.1, α.2, rfl⟩, (hφ α).symm⟩

namespace MarkedPerturbation

variable (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hreg : IsRegularValue R 𝒰 Λ q₀)
  {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) {ℓ : E ≃L[ℝ] EuclideanSpace ℝ (Fin m)} (hΦq : ∀ᶠ q in 𝓝 q₀, Φ q = ℓ (extChartAt 𝓘(ℝ, E) q₀ q))

include h hn hR hreg hΦq in
/-- **An operator of a branch at a rigid block over a regular value** is onto, its kernel has the dimension `2 n - 1 = dim Q`, and the derivative of the value of the marked sphere maps the kernel onto `T_{q₀} Q`. -/
theorem onto_at_block {β : Building H 3 (δ.δ 0).δ} (hβ : IsRigidBlock R 𝒰 Λ q₀ β) {x : R.S.A.X.PObj.Level 1} (hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ β) (p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)) {L : Op R x} (hL : L ∈ branchOps R Λ x) :
    (∃ S ∈ p.linSet R.F, Reads p L S) ∧ Surjective L ∧ Module.finrank ℝ (LinearMap.ker L) = m ∧ dMark R hΦ '' kerCarrier L = univ := by
  have hF := (isTameFredholm_rep hn hR).1
  have hm : (m : ℤ) + 1 = 2 * n := by exact_mod_cast value_dim H ℓ
  have h1 := h.reads_branch hn hR hβ.1 (k := m) (by rw [hm]; exact hβ.2.1) hx p hL
  have h2 := exists_clm_imageVec_fiber (isScSmoothMap_markVal (R := R) hΦ) p.c.isChart p.mem_source
  exact ⟨⟨h1.choose, h1.choose_spec.1, h1.choose_spec.2.1⟩, h1.choose_spec.2.1.surjective_iff.2 h1.choose_spec.2.2.1,
    image_kerCarrier_eq_univ h1.choose_spec.2.1 h2.choose_spec (p.isFredholm_of_mem_linSet hF.2 _ h1.choose_spec.1).finite_ker h1.choose_spec.2.2.2 (h.operator_at_block hn hR hreg hΦ hΦq hF hβ hx hL)⟩

end MarkedPerturbation

/-! ## 2. The signed count at three parts -/

/-- **The signed count at `x` is the product of the signed counts at the three parts**, up to the factor `t`, if `Λ` is along the germ the product of the `Λ_b` and this holds for the signs of the related operators. -/
theorem branchSum_three {x : R.S.A.X.PObj.Level 1} {xb : Fin 3 → R.S.A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm R.S.A R.F x xb G) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) {Λb : Fin 3 → FormSpace δ → ℚ≥0} (hprod : 𝔤.toVarGerm.IsProductAlong (pullΛ R Λ) fun b => pullΛ R (Λb b))
    (D : LocalLinData R.S.A (pullΛ R Λ) x) (Db : ∀ b, Nonempty (LocalLinData R.S.A (pullΛ R (Λb b)) (xb b))) (hpos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x))) (t : ℚ) {s : Op R x → ℚ} {sb : ∀ b, Op R (xb b) → ℚ}
    (hs : ∀ L ∈ branchOps R Λ x, ∀ Lb : ∀ b, Op R (xb b), (∀ b, Lb b ∈ branchOps R (Λb b) (xb b)) → 𝔤.toVarGerm.Related L Lb → s L = t * sb 0 (Lb 0) * sb 1 (Lb 1) * sb 2 (Lb 2)) :
    branchSum R Λ s = t * branchSum R (Λb 0) (sb 0) * branchSum R (Λb 1) (sb 1) * branchSum R (Λb 2) (sb 2) := by
  classical
  let σ : ∀ b, Op R (xb b) → ℚ := Function.update sb 0 fun L => t * sb 0 L
  have h0 : σ 0 = fun L => t * sb 0 L := Function.update_self _ _ _
  have h1 : σ 1 = sb 1 := Function.update_of_ne (by decide) _ _
  have h2 : σ 2 = sb 2 := Function.update_of_ne (by decide) _ _
  have key := 𝔤.toVarGerm.sum_linearization_eq_prod hF (fun b u hu => 𝔤.n_f b u hu) hprod D (fun b => (Db b).some) hpos (NNRat.castHom ℚ) (S := s) (Sb := σ) fun L hL Lb hLb hr => by
    rw [Fin.prod_univ_three, h0, h1, h2]
    exact hs L hL Lb hLb hr
  rw [Fin.prod_univ_three, h0, h1, h2] at key
  have h3 : ((linearization R.F (pullΛ R (Λb 0)) (xb 0)).sum fun L q => NNRat.castHom ℚ q * (t * sb 0 L)) = t * branchSum R (Λb 0) (sb 0) := by
    unfold ConsistentPerturbation.branchSum Finsupp.sum
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun L _ => mul_left_comm _ _ _
  rw [h3] at key
  exact key

/-! ## 3. The count at a split block -/

namespace MarkedPerturbation

variable (h : MarkedPerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hreg : IsRegularValue R 𝒰 Λ q₀)
  {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) {ℓ : E ≃L[ℝ] EuclideanSpace ℝ (Fin m)} (hΦq : ∀ᶠ q in 𝓝 q₀, Φ q = ℓ (extChartAt 𝓘(ℝ, E) q₀ q))
  {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

/-- The classes of the buildings along a germ lie in a given open set near the centre. -/
theorem eventually_class_mem {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) {V : ScBanach} {γ : V 0 → R.S.A.Obj} (hγ : Tendsto γ (𝓝 0) (𝓝 (R.S.A.X.PObj.levelVal 1 x))) {N : Set (BldSpace δ)} (hN : IsOpen N) (hx : R.g (R.S.A.X.PObj.levelVal 1 x) ∈ N) :
    ∀ᶠ w in 𝓝 (0 : V 0), buildingClass δ (T.bld (γ w)) ∈ N := by
  filter_upwards [((continuous_g R).continuousAt.tendsto.comp hγ).eventually (hN.mem_nhds hx), hγ.eventually (T.iso.base.isOpen_source.mem_nhds T.mem)] with w h1 h2
  rw [buildingClass_bld T h2]
  exact h1

include h hn hR hreg hΦq in
/-- **The signed count at `b₁ ⊔ b₂ ⊔ c` is the product of the signed counts at the three parts** `b₁ ⊔ c`, `b₂ ⊔ c`, `c`, up to the sign of the order of the ends, for a decoration with the ends in the order `N₂ N₁`, `P₂ P₁`. The hypotheses are the sign of a union with a common part (`IsBlockUnion`) and the product formula for `Λ` near the building. -/
theorem exists_count_split (S : BranchSigns R Λ par bp (IsBlockPoint R 𝒰 Λ q₀)) {o : DecoOrientation hF bp} (hS : S.sgn = blockSignOf hΦ o) {Cls : Building H 3 (δ.δ 0).δ → Prop} (hU : IsBlockUnion par hΦ Cls o)
    {α : Building H 3 (δ.δ 0).δ} (ht : α.data.top = 0) (hα : IsRigidBlock R 𝒰 Λ q₀ α) (hC : Cls α) {W₁ W₂ : Set α.dom.S} (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0) (hu : W₁ ∪ W₂ = univ)
    (r₁ : IsRigidBlock R 𝒰 Λ q₀ (Building.part h₁)) (r₂ : IsRigidBlock R 𝒰 Λ q₀ (Building.part h₂)) (r₃ : IsRigidBlock R 𝒰 Λ q₀ (Building.part hc)) (hi : (Building.part hc).inv = sphereInv)
    (hv : ∃ N N₁ N₂ N₃ : Set (BldSpace δ), (IsOpen N ∧ buildingClass δ α ∈ N) ∧ (IsOpen N₁ ∧ buildingClass δ (Building.part h₁) ∈ N₁) ∧ (IsOpen N₂ ∧ buildingClass δ (Building.part h₂) ∈ N₂) ∧ (IsOpen N₃ ∧ buildingClass δ (Building.part hc) ∈ N₃) ∧
      ∀ (γ : Building H 3 (δ.δ 0).δ) {V₁ V₂ : Set γ.dom.S} (h₁ : γ.data.IsPart V₁ 0 0) (h₂ : γ.data.IsPart V₂ 0 0) (hc : γ.data.IsPart (V₁ ∩ V₂) 0 0), V₁ ∪ V₂ = univ → buildingClass δ γ ∈ N → buildingClass δ (Building.part h₁) ∈ N₁ → buildingClass δ (Building.part h₂) ∈ N₂ → buildingClass δ (Building.part hc) ∈ N₃ →
        ∀ e : γ.Forms, Λ (formClass γ e) = Λ (formClass (Building.part h₁) (resPart h₁ e)) * Λ (formClass (Building.part h₂) (resPart h₂ e)) * Λ (formClass (Building.part hc) (resPart hc e)))
    (d₁ : Deco bp (Building.part h₁)) (d₂ : Deco bp (Building.part h₂)) (dc : Deco bp (Building.part hc)) :
    ∃ d : Deco bp α, d.N.map α.data.orbit = d₂.N.map (Building.part h₂).data.orbit ++ d₁.N.map (Building.part h₁).data.orbit ∧ d.P.map α.data.orbit = d₂.P.map (Building.part h₂).data.orbit ++ d₁.P.map (Building.part h₁).data.orbit ∧
      S.count α d = faceSign (emptyMatching _ _) d₁ d₂ par * S.count _ d₁ * S.count _ d₂ * S.count _ dc := by
  have hnt := h.not_isTrivialCyl_of_top hα.1 ht
  have he : (Building.part hc).data.neg = ∅ ∧ (Building.part hc).data.pos = ∅ := by
    have k := Deco.eq_nil_of_inv hi dc
    exact ⟨eq_empty_of_forall_notMem fun z hz => by simpa [k.1] using (dc.memN z).2 hz, eq_empty_of_forall_notMem fun z hz => by simpa [k.2] using (dc.memP z).2 hz⟩
  obtain ⟨x, T, xb, Tb, Y, G, 𝔤, hg, f₁, f₂, fc, e, heN, heP, hs⟩ := hU ht hC hnt h₁ h₂ hc hu he.1 he.2 d₁ d₂ dc
  obtain ⟨f⟩ := hg.iso
  have hx : R.g (R.S.A.X.PObj.levelVal 1 x) = buildingClass δ α := (class_bld T).trans (buildingClass_eq.2 ⟨f.symm⟩)
  have hx1 : R.g (R.S.A.X.PObj.levelVal 1 (xb 0)) = buildingClass δ (Building.part h₁) := (class_bld (Tb 0)).trans (buildingClass_eq.2 ⟨f₁.symm⟩)
  have hx2 : R.g (R.S.A.X.PObj.levelVal 1 (xb 1)) = buildingClass δ (Building.part h₂) := (class_bld (Tb 1)).trans (buildingClass_eq.2 ⟨f₂.symm⟩)
  have hx3 : R.g (R.S.A.X.PObj.levelVal 1 (xb 2)) = buildingClass δ (Building.part hc) := (class_bld (Tb 2)).trans (buildingClass_eq.2 ⟨fc.symm⟩)
  have hrb : ∀ b, ∃ β : Building H 3 (δ.δ 0).δ, IsRigidBlock R 𝒰 Λ q₀ β ∧ R.g (R.S.A.X.PObj.levelVal 1 (xb b)) = buildingClass δ β := fun b => by
    fin_cases b
    exacts [⟨_, r₁, hx1⟩, ⟨_, r₂, hx2⟩, ⟨_, r₃, hx3⟩]
  have hys := h.mem_smoothSet hR hF hα.1 hx
  have hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet := fun b => let ⟨_, h1, h2⟩ := hrb b; h.mem_smoothSet hR hF h1.1 h2
  have hΛ : partsΛ Λ Λ Λ = fun _ => Λ := funext fun b => by fin_cases b <;> rfl
  have t0 : Tendsto 𝔤.pt (𝓝 0) (𝓝 (R.S.A.X.PObj.levelVal 1 x)) := by
    have h3 := 𝔤.toVarGerm.continuousAt_pt.tendsto
    rwa [𝔤.toVarGerm.pt_zero] at h3
  have tb : ∀ b, Tendsto (𝔤.ptb b) (𝓝 0) (𝓝 (R.S.A.X.PObj.levelVal 1 (xb b))) := fun b => by
    have h2 : ContinuousAt (𝔤.toVarGerm.ptb b) 0 := ((𝔤.cb b).φ.continuousOn_invFun.comp (𝔤.smooth_gb b).isSc1.isSc0.continuousOn_base (𝔤.maps_gb b)).continuousAt (𝔤.isOpen.mem_nhds 𝔤.zero_mem)
    have h3 := h2.tendsto
    rwa [𝔤.toVarGerm.ptb_zero] at h3
  have hprod : 𝔤.toVarGerm.IsProductAlong (pullΛ R Λ) fun _ => pullΛ R Λ := by
    obtain ⟨N, N₁, N₂, N₃, ⟨a, a'⟩, ⟨b, b'⟩, ⟨c, c'⟩, ⟨g, g'⟩, hN⟩ := hv
    have h4 := commonGermProduct R h₁ h₂ hc T Tb 𝔤 hg (Λ := Λ) (Λ₁ := Λ) (Λ₂ := Λ) (Λc := Λ) (by
      filter_upwards [eventually_class_mem T t0 a (hx ▸ a'), eventually_class_mem (Tb 0) (tb 0) b (hx1 ▸ b'), eventually_class_mem (Tb 1) (tb 1) c (hx2 ▸ c'), eventually_class_mem (Tb 2) (tb 2) g (hx3 ▸ g')] with w m0 m1 m2 m3
      intro V₁ V₂ k₁ k₂ k₃ hV i₁ i₂ i₃ e
      exact hN _ k₁ k₂ k₃ hV m0 (buildingClass_eq.2 i₁ ▸ m1) (buildingClass_eq.2 i₂ ▸ m2) (buildingClass_eq.2 i₃ ▸ m3) e)
    rwa [hΛ] at h4
  have hpos : 0 < pullΛ R Λ (R.F (R.S.A.X.PObj.levelVal 1 x)) := by rw [pullΛ_section hR hF.1.1.1 Λ hx]; exact hα.1.2
  have hC' := h.isCountable (q₀ := q₀) hR hF
  have ha := (Deco.Along.map f.symm e).symm
  have key := branchSum_three 𝔤 hF (Λ := Λ) (Λb := fun _ => Λ) hprod (h.nonempty_localLinData (hx ▸ hα.1.1)).some (fun b => let ⟨_, h1, h2⟩ := hrb b; h.nonempty_localLinData (h2 ▸ h1.1.1)) hpos (faceSign (emptyMatching _ _) d₁ d₂ par)
    (s := S.sgn x T e) (sb := fun b => blockSignOf hΦ o (xb b) (Tb b) (Fin.cases (motive := fun b => Deco bp ((Tb b).bld (R.S.A.X.PObj.levelVal 1 (xb b)))) (d₁.map f₁) (Fin.cases (d₂.map f₂) (Fin.cases (dc.map fc) fun i => i.elim0)) b)) fun L hL Lb hLb hrel => by
      have k := fun b => h.onto_at_block hn hR hreg hΦ hΦq (hrb b).choose_spec.1 (hrb b).choose_spec.2 (𝔤.pointb hyb b) (hLb b)
      rw [hS]
      exact hs hys hyb L Lb hrel (h.onto_at_block hn hR hreg hΦ hΦq hα hx (𝔤.point hys) hL).1 (fun b => (k b).1) (fun b => (k b).2.1) (fun b => (k b).2.2.1) fun b => (k b).2.2.2
  refine ⟨e.map f.symm, (Deco.Along.map f.symm e).orbits.1.trans heN, (Deco.Along.map f.symm e).orbits.2.trans heP, ?_⟩
  rw [S.count_eq hC' hF (Or.inl hα) ha, S.count_eq hC' hF (Or.inl r₁) (Deco.Along.map f₁ d₁), S.count_eq hC' hF (Or.inl r₂) (Deco.Along.map f₂ d₂), S.count_eq hC' hF (Or.inl r₃) (Deco.Along.map fc dc), key, hS]
  rfl

end MarkedPerturbation

/-! ## 4. The count of a perturbation is multiplicative -/

/-- A decoration of a split building for which the ends stand in the order `N₂ N₁`, `P₂ P₁`. -/
theorem Building.IsSplit.exists_deco {β : Building H 3 (δ.δ 0).δ} {h : β.IsMarked} (ht : β.data.top = 0) {W₁ W₂ : Set β.dom.S} (hW : β.IsSplit h W₁ W₂) (d₀ : Deco bp β) (d₁ : Deco bp (Building.part hW.left)) (d₂ : Deco bp (Building.part hW.right)) :
    ∃ d : Deco bp β, d.N.map β.data.orbit = d₂.N.map (Building.part hW.right).data.orbit ++ d₁.N.map (Building.part hW.left).data.orbit ∧ d.P.map β.data.orbit = d₂.P.map (Building.part hW.right).data.orbit ++ d₁.P.map (Building.part hW.left).data.orbit := by
  have hB := hW.inv_add ht
  have l2 : β.inv.2.1 = (d₂.N.map (Building.part hW.right).data.orbit ++ d₁.N.map (Building.part hW.left).data.orbit : List (OrbitsStar H)) := by
    have h1 : (Building.part hW.left).inv.2.1 + (Building.part hW.right).inv.2.1 = β.inv.2.1 + 0 := congrArg (fun t => t.2.1) hB
    rw [add_zero] at h1
    rw [← h1, ← Multiset.coe_add, add_comm]
    exact congrArg₂ _ (labels_eq_coe d₂.nodupN d₂.memN _) (labels_eq_coe d₁.nodupN d₁.memN _)
  have l3 : β.inv.2.2 = (d₂.P.map (Building.part hW.right).data.orbit ++ d₁.P.map (Building.part hW.left).data.orbit : List (OrbitsStar H)) := by
    have h1 : (Building.part hW.left).inv.2.2 + (Building.part hW.right).inv.2.2 = β.inv.2.2 + 0 := congrArg (fun t => t.2.2) hB
    rw [add_zero] at h1
    rw [← h1, ← Multiset.coe_add, add_comm]
    exact congrArg₂ _ (labels_eq_coe d₂.nodupP d₂.memP _) (labels_eq_coe d₁.nodupP d₁.memP _)
  obtain ⟨d, -, e1, e2⟩ := d₀.exists_order l2 l3
  exact ⟨d, e1, e2⟩

theorem BlockSigns.count_neg {S₀ : CurveSigns R 𝒰₀ Λ₀ par bp} {S₁ : CurveSigns R 𝒰₁ Λ₁ par bp} (S : BlockSigns S₀ S₁ 𝒰 Λ q₀) {α : Building H 3 (δ.δ 0).δ} (d : Deco bp α) : S.neg.count α d = -S.count α d := by
  unfold BranchSigns.count
  split_ifs with h3
  · exact BlockSigns.branchSum_neg _
  · exact neg_zero.symm

section Main

variable {𝒟₀ 𝒟₁ : BClass H → ClassData δ} {𝒟 : Position × BClass H → ClassData δ} (hD : MarkedData R 𝒟₀ 𝒟₁ 𝒟)

variable (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (hc : ModuliCompact δ) (hI : ∀ b, ¬ Position.Empty δ .block b → BlockInv R 𝒟 b)
  (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (hq : NoLowIndex R (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) q₀) (hreg : IsRegularValue R (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) q₀)
  {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) {ℓ : E ≃L[ℝ] EuclideanSpace ℝ (Fin m)} (hΦq : ∀ᶠ q in 𝓝 q₀, Φ q = ℓ (extChartAt 𝓘(ℝ, E) q₀ q))
  {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

include hD h₀ h₁ hc hI hn hR hq hreg hΦq in
/-- **The count of the rigid blocks of a perturbation is multiplicative over the components.** Let the data satisfy the product conditions `BlockInv`, let `q₀` be a regular value without solutions of lower index over it, and let the signs come from orientations with the sign rule `IsBlockUnion` at the rigid blocks with one floor. If `S'` is that one of `S`, `-S` for which the constant sphere has the count `1`, then the count of `S'` satisfies `BlockCount.IsProduct`. -/
theorem isProduct_blockCount (hN : H.IsNondegenerate) (hM : MarkedPerturbation R (unionU 𝒟₀) (unionΛ 𝒟₀) (unionU 𝒟₁) (unionΛ 𝒟₁) (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟))) (hg : IsGenericValue R (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) q₀)
    {S₀ : CurveSigns R (unionU 𝒟₀) (unionΛ 𝒟₀) (czParity J) bp} {S₁ : CurveSigns R (unionU 𝒟₁) (unionΛ 𝒟₁) (czParity J) bp} (S S' : BlockSigns S₀ S₁ (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) q₀) (hS' : S' = S ∨ S' = S.neg)
    {P : Set S2} (hP : P.ncard = 3) (hpos : ∀ d, S'.count (constSphere q₀ hP (δ.δ 0).δ) d = 1) {o : DecoOrientation hF bp} (hS : S.sgn = blockSignOf hΦ o) {Cls : Building H 3 (δ.δ 0).δ → Prop} (hU : IsBlockUnion (czParity J) hΦ Cls o)
    (hC : ∀ β, IsRigidBlock R (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) q₀ β → β.data.top = 0 → Cls β) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) :
    (S'.blockCount hM hn hR hc hN hg).IsProduct where
  marked β d hd _ := hM.isMarked (S'.isRigidBlock_of_blockCount hM hn hR hc hN hg hd).1
  mul β h ht W₁ W₂ hW d₁ d₂ := by
    have hsol := fun b hb => (hI b hb).sols
    have hiff := hW.isRigidBlock_iff hD h₀ h₁ hc hsol hn hR ht hq
    by_cases hβ : IsRigidBlock R (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) q₀ β
    · obtain ⟨r₁, r₂⟩ := hiff.1 hβ
      have r₃ := hW.isRigidBlock_inter hD h₀ h₁ hc hsol hn hR ht hβ.1 hβ.2.2
      have hi : (Building.part (hW.isPart_inter ht)).inv = sphereInv := by
        refine (BuildingData.inv_restrict (hW.isPart_inter ht) le_rfl (δ.δ 0).pos).trans ?_
        rw [hW.inter]; exact slab_sphereIdx h ht
      obtain ⟨d, e1, e2, e3⟩ := hM.exists_count_split hn hR hreg hΦ hΦq S.toBranchSigns hS hU ht hβ (hC β hβ ht) hW.left hW.right (hW.isPart_inter ht) hW.union r₁ r₂ r₃ hi (hW.exists_nhds_value hD hI ht hβ.1) d₁ d₂ (dec _)
      have h3 : S'.count (Building.part (hW.isPart_inter ht)) (dec _) = 1 := by
        obtain ⟨f⟩ := hM.exists_iso_of_inv r₃.1 hi r₃.2.2 hP
        exact (S'.count_iso (hM.isCountable hR (isTameFredholm_rep hn hR).1) (isTameFredholm_rep hn hR).1 (Or.inl r₃) (Deco.Along.map f.symm (dec _))).symm.trans (hpos _)
      refine ⟨d, e1, e2, ?_⟩
      rw [S'.blockCount_apply hM hn hR hc hN hg hβ, S'.blockCount_apply hM hn hR hc hN hg r₁, S'.blockCount_apply hM hn hR hc hN hg r₂]
      rcases hS' with rfl | rfl
      · rw [e3, h3, mul_one]
      · rw [S.count_neg] at h3
        rw [S.count_neg, S.count_neg, S.count_neg, e3, show S.count (Building.part (hW.isPart_inter ht)) (dec _) = -1 by linarith]
        ring
    · obtain ⟨d, e1, e2⟩ := hW.exists_deco ht (dec β) d₁ d₂
      refine ⟨d, e1, e2, ?_⟩
      have z : ∀ {γ : Building H 3 (δ.δ 0).δ} (d : Deco bp γ), ¬ IsRigidBlock R (unionU (blockData 𝒟)) (unionΛ (blockData 𝒟)) q₀ γ → (S'.blockCount hM hn hR hc hN hg).σ γ d = 0 := fun d hγ => if_neg hγ
      rw [z d hβ]
      rcases not_and_or.1 (mt hiff.2 hβ) with k | k
      · rw [z d₁ k, mul_zero, zero_mul]
      · rw [z d₂ k, mul_zero]

end Main

end SFT
