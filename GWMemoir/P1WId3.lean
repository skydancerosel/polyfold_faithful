import GWMemoir.P1WId2
import GWMemoir.GwIsoFormCmpASob
import GWMemoir.GwIsoIsoLoc
import GWMemoir.SobInvManifold
import GWMemoir.NodeQHComp
import GWMemoir.P1Sol3

/-!
# The local class `H²` of forms along a map into `S²`: products and changes of coordinates

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1, 1.4
(pp. 3–4) and §1.2 (p. 7).  The class `SobInvAt` of `GWMemoir.SobInvChart`: continuity at the
point and all small cut-offs in `H^{k,0}`.

* `p1wi_mono`: the class `k` is contained in the class `m ≤ k`;
* `p1wi_smooth`: smooth maps are of every class;
* **`p1wi_mul`**, **`p1wi_bilin`**: the product of a map of class `3` and a map of class `2` is of
  class `2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-- `T ∘ g` is of class `k ≥ 3` for `g` of class `k` and `T` smooth near the value. -/
theorem p1wi_sob_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : (ℝ × ℝ) ≃L[ℝ] V} {g : V → E} {z : V}
    (hg : SobInvAt L 3 g z) {T : E → F} {U : Set E} (hU : IsOpen U) (hgz : g z ∈ U)
    (hT : ∀ y ∈ U, ContDiffAt ℝ ∞ T y) : SobInvAt L 3 (fun v => T (g v)) z := by
  exact nodeQH_sobInvAt_comp le_rfl hg hU hgz hT

section Class

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {L : (ℝ × ℝ) ≃L[ℝ] V} {k m : ℕ} {w : V}

lemma p1wi_good_mono (h : m ≤ k) {F : ℝ × ℝ → ℝ} (hF : SobInvGood k F) : SobInvGood m F :=
  sobInvGood_of hF.memLp fun a b hab => hF.memH a b (hab.trans h)

/-- The class `k` is contained in the class `m ≤ k`. -/
theorem p1wi_mono (h : m ≤ k) {g : V → E} (hg : SobInvAt L k g w) : SobInvAt L m g w :=
  ⟨hg.1, hg.2.mono fun _ hε ℓ => p1wi_good_mono h (hε ℓ)⟩

/-- **The product of two functions of the classes `3` and `2`.** -/
theorem p1wi_mul {f g : V → ℝ} (hf : SobInvAt L 3 f w) (hg : SobInvAt L 2 g w) :
    SobInvAt L 2 (fun v => f v * g v) w := by
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := ((hf.2.and hg.2).and self_mem_nhdsWithin).exists
  have hε : 0 < ε := hε
  refine saG_sobInvAt_of_cut (hf.1.mul hg.1) (ε := ε * (1 / 16)) (by positivity) fun ℓ => ?_
  obtain ⟨a, ha⟩ := h1 (ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨b, hb⟩ := h2 (ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨c, hc, -⟩ := SobAlg.exists_mul (m := 3) (k := 2) le_rfl le_rfl (by norm_num)
    le_rfl le_rfl a b
  have hP : SobInvGood 2 fun p =>
      sobInv_χ p ^ 2 * (f (sobInv_pl L w ε p) * g (sobInv_pl L w ε p)) := by
    refine (saG_good_of_H _ c).congr_ae ?_
    filter_upwards [ha, hb, hc] with p h1 h2 h3
    rw [h3, h1, h2]
    simp only [sobInv_cut, ContinuousLinearMap.id_apply]
    ring
  have hcen : sobInv_pl L w ε (0, 1 / 2) = w := by simp [sobInv_pl]
  have h := saG_good_recut (k := 2) hP (p₁ := (0, 1 / 2)) (ρ := 1 / 16) (by norm_num)
    (b := fun p => sobInv_χ p ^ 2)
    (G := fun p => f (sobInv_pl L w (ε * (1 / 16)) p) * g (sobInv_pl L w (ε * (1 / 16)) p))
    (sobInv_contDiff_χ.pow 2)
    (fun p _ => by simp only [saG_pl_theta, hcen])
    (fun p hp => pow_ne_zero 2 (saG_chi_pos (saG_theta_small (by norm_num) hp)).ne')
    (fun p hp => saG_mem_strip (saG_theta_small (by norm_num) hp).le)
  refine (h.const_mul (ℓ 1)).congr_ae (Eventually.of_forall fun p => ?_)
  have hℓ : ∀ r : ℝ, ℓ r = ℓ 1 * r := fun r => by
    rw [mul_comm, ← smul_eq_mul, ← ℓ.map_smul, smul_eq_mul, mul_one]
  simp only [sobInv_cut]
  rw [hℓ (f _ * g _)]
  ring

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The `i`-th coordinate as a continuous linear form. -/
def p1wiCo (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)

lemma p1wiCo_sum [FiniteDimensional ℝ E] (x : E) :
    ∑ i, p1wiCo E i x • Module.finBasis ℝ E i = x := (Module.finBasis ℝ E).sum_repr x

lemma p1wi_sum {ι : Type*} (s : Finset ι) {g : ι → V → E} (h : ∀ i ∈ s, SobInvAt L k (g i) w) :
    SobInvAt L k (fun v => ∑ i ∈ s, g i v) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sobInvAt_const L (0 : E) w
  | insert i s hi ih =>
    have h1 := (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine h1.congr (Eventually.of_forall fun v => ?_)
    simp [Finset.sum_insert hi]

/-- A map into a finite dimensional space is of class `k` when its coordinates are. -/
theorem p1wi_of_coord [FiniteDimensional ℝ E] {g : V → E}
    (h : ∀ i, SobInvAt L k (fun v => p1wiCo E i (g v)) w) :
    SobInvAt L k g w := by
  have h1 := p1wi_sum (L := L) (k := k) (w := w) Finset.univ fun i _ =>
    gwIsoCmpA_sobInvAt_vec (h i) (Module.finBasis ℝ E i)
  refine h1.congr (Eventually.of_forall fun v => ?_)
  exact p1wiCo_sum (g v)

theorem p1wi_coord [FiniteDimensional ℝ E] {g : V → E} (h : SobInvAt L k g w) (i) :
    SobInvAt L k (fun v => p1wiCo E i (g v)) w :=
  gwIsoIR_sobInvAt_clm h (p1wiCo E i)

/-- **The product `B(f, g)` of maps of the classes `3` and `2`**, `B` bilinear. -/
theorem p1wi_bilin [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (B : E →L[ℝ] F →L[ℝ] G)
    {f : V → E} {g : V → F} (hf : SobInvAt L 3 f w) (hg : SobInvAt L 2 g w) :
    SobInvAt L 2 (fun v => B (f v) (g v)) w := by
  have h := p1wi_sum (L := L) (k := 2) (w := w) Finset.univ fun i _ =>
    p1wi_sum (L := L) (k := 2) (w := w) Finset.univ fun j _ =>
      gwIsoCmpA_sobInvAt_vec (p1wi_mul (p1wi_coord hf i) (p1wi_coord hg j))
        (B (Module.finBasis ℝ E i) (Module.finBasis ℝ F j))
  refine h.congr (Eventually.of_forall fun v => ?_)
  have e : B (f v) (g v) = B (∑ i, p1wiCo E i (f v) • Module.finBasis ℝ E i)
      (∑ j, p1wiCo F j (g v) • Module.finBasis ℝ F j) := by rw [p1wiCo_sum, p1wiCo_sum]
  refine Eq.trans ?_ e.symm
  simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, FunLike.coe_smul,
    Pi.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

/-- **Smooth maps are of every class.** -/
theorem p1wi_smooth [FiniteDimensional ℝ E] {g : V → E} (h : ∀ᶠ v in 𝓝 w, ContDiffAt ℝ ∞ g v) :
    SobInvAt L k g w := by
  refine p1wi_of_coord fun i => ?_
  have h1 := (sobInvAt_const (k := k) L (1 : ℝ) w).smul
    (h := fun v => p1wiCo E i (g v)) (h.mono fun v hv =>
      (p1wiCo E i).contDiff.contDiffAt.comp v hv)
  exact h1.congr (Eventually.of_forall fun v => by simp)

end Class

section More

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [FiniteDimensional ℝ G]
variable {L : (ℝ × ℝ) ≃L[ℝ] V} {k : ℕ} {w : V}

theorem p1wi_pair {f : V → E} {g : V → F} (hf : SobInvAt L k f w) (hg : SobInvAt L k g w) :
    SobInvAt L k (fun v => (f v, g v)) w := by
  have h := (gwIsoIR_sobInvAt_clm hf (ContinuousLinearMap.inl ℝ E F)).add
    (gwIsoIR_sobInvAt_clm hg (ContinuousLinearMap.inr ℝ E F))
  exact h.congr (Eventually.of_forall fun v => by simp)

/-- `T ∘ f` is of class `3` for `f` of class `3` and `T` smooth near `f(w)`. -/
theorem p1wi_comp {f : V → E} (hf : SobInvAt L 3 f w) {T : E → F}
    (hT : ∀ᶠ y in 𝓝 (f w), ContDiffAt ℝ ∞ T y) : SobInvAt L 3 (fun v => T (f v)) w := by
  obtain ⟨U, hU, hUo, hw⟩ := eventually_nhds_iff.1 hT
  exact p1wi_sob_comp hf hUo hw hU

/-- The composition of a class `3` and a class `2` family of linear maps. -/
theorem p1wi_clm32 {A : V → F →L[ℝ] G} {B : V → E →L[ℝ] F} (hA : SobInvAt L 3 A w)
    (hB : SobInvAt L 2 B w) : SobInvAt L 2 (fun v => (A v).comp (B v)) w :=
  p1wi_bilin (ContinuousLinearMap.compL ℝ E F G) hA hB

theorem p1wi_clm23 {A : V → F →L[ℝ] G} {B : V → E →L[ℝ] F} (hA : SobInvAt L 2 A w)
    (hB : SobInvAt L 3 B w) : SobInvAt L 2 (fun v => (A v).comp (B v)) w :=
  p1wi_bilin (ContinuousLinearMap.compL ℝ E F G).flip hB hA

theorem p1wi_clm33 {A : V → F →L[ℝ] G} {B : V → E →L[ℝ] F} (hA : SobInvAt L 3 A w)
    (hB : SobInvAt L 3 B w) : SobInvAt L 3 (fun v => (A v).comp (B v)) w :=
  p1wi_comp (p1wi_pair hA hB) (T := fun p : (F →L[ℝ] G) × (E →L[ℝ] F) => p.1.comp p.2)
    (Eventually.of_forall fun _ => contDiffAt_fst.clm_comp contDiffAt_snd)

/-- **The class from one cut-off in the reading of the library** and continuity on a disc. -/
theorem p1wi_of_memH {g : V → E} (hc : ContinuousAt g w) {ε : ℝ} (hε : 0 < ε)
    (hcd : ContinuousOn (fun p => g (sobInv_pl L w ε p)) areaHDisc)
    (h : ∀ ℓ : E →L[ℝ] ℝ, MemH k 0 (sobInv_cut L g ℓ w ε)) : SobInvAt L k g w := by
  refine saG_sobInvAt_of_cut hc (ε := ε * (1 / 16)) (by positivity) fun ℓ => ?_
  obtain ⟨G, hG, hGe⟩ := p1so_good_of_memH (h ℓ)
    (sobInv_contDiff_χ.continuous.continuousOn.mul (ℓ.continuous.comp_continuousOn hcd))
  have hcen : sobInv_pl L w ε (0, 1 / 2) = w := by simp [sobInv_pl]
  refine saG_good_recut (k := k) hG (p₁ := (0, 1 / 2)) (ρ := 1 / 16) (by norm_num)
    (b := sobInv_χ) sobInv_contDiff_χ (fun p hp => ?_)
    (fun p hp => (saG_chi_pos (saG_theta_small (by norm_num) hp)).ne')
    (fun p hp => saG_mem_strip (saG_theta_small (by norm_num) hp).le)
  have hD : saGTheta (0, 1 / 2) (1 / 16) p ∈ areaHDisc := by
    have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 8 := hp
    change (saGTheta (0, 1 / 2) (1 / 16) p).1 ^ 2 +
      ((saGTheta (0, 1 / 2) (1 / 16) p).2 - 1 / 2) ^ 2 < 1 / 16
    simp only [saGTheta]
    simp
    nlinarith
  rw [hGe hD]
  simp only [sobInv_cut, saG_pl_theta, hcen]

end More

/-! ## 2. Local parametrizations of a surface -/

section Par

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- **`τ` is a local parametrization near `v₀`** with the smooth local inverse `ρ`. -/
structure P1WiPar {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M] (τ : F → M) (ρ : M → F)
    (v₀ : F) : Prop where
  smooth : ∀ᶠ v in 𝓝 v₀, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E2) ∞ τ v
  smooth_inv : ∀ᶠ y in 𝓝 (τ v₀), ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ ρ y
  left : ∀ᶠ v in 𝓝 v₀, ρ (τ v) = v
  right : ∀ᶠ y in 𝓝 (τ v₀), τ (ρ y) = y

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M]
  {τ : F → M} {ρ : M → F} {v₀ : F} {τ' : F' → M} {ρ' : M → F'} {v₁ : F'}

lemma P1WiPar.cont (P : P1WiPar τ ρ v₀) : ContinuousAt τ v₀ := P.smooth.self_of_nhds.continuousAt

lemma P1WiPar.cont_inv (P : P1WiPar τ ρ v₀) : ContinuousAt ρ (τ v₀) :=
  P.smooth_inv.self_of_nhds.continuousAt

/-- The change of parametrizations `θ = ρ ∘ τ'`: smooth, with the smooth inverse `ρ' ∘ τ`. -/
theorem P1WiPar.change (P : P1WiPar τ ρ v₀) (P' : P1WiPar τ' ρ' v₁) (h : τ v₀ = τ' v₁) :
    ρ (τ' v₁) = v₀ ∧ ∀ᶠ v in 𝓝 v₁, ContDiffAt ℝ ∞ (ρ ∘ τ') v ∧ ρ' (τ (ρ (τ' v))) = v ∧
      DifferentiableAt ℝ (ρ' ∘ τ) (ρ (τ' v)) ∧ τ (ρ (τ' v)) = τ' v ∧
      ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E2) ∞ τ (ρ (τ' v)) := by
  have h0 : ρ (τ' v₁) = v₀ := by rw [← h]; exact P.left.self_of_nhds
  refine ⟨h0, ?_⟩
  have hc : Tendsto τ' (𝓝 v₁) (𝓝 (τ v₀)) := by rw [h]; exact P'.cont
  have hc2 : Tendsto (fun v => ρ (τ' v)) (𝓝 v₁) (𝓝 v₀) := by
    have := P.cont_inv.tendsto.comp hc
    rwa [P.left.self_of_nhds] at this
  have hs' : ∀ᶠ y in 𝓝 (τ v₀), ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F') ∞ ρ' y := by
    rw [h]; exact P'.smooth_inv
  filter_upwards [P'.smooth, hc.eventually P.smooth_inv, hc.eventually P.right, P'.left,
    hc2.eventually P.smooth, hc.eventually hs'] with v h1 h2 h3 h4 h5 h6
  have e : τ (ρ (τ' v)) = τ' v := h3
  refine ⟨contMDiffAt_iff_contDiffAt.1 (h2.comp v h1), by rw [e, h4], ?_, e, h5⟩
  have h7 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F') ∞ ρ' (τ (ρ (τ' v))) := by rw [e]; exact h6
  exact (contMDiffAt_iff_contDiffAt.1 (h7.comp _ h5)).differentiableAt (by simp)

/-- **The class of a function on the surface in a parametrization.** -/
theorem p1wi_fun_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {L : (ℝ × ℝ) ≃L[ℝ] F} {L' : (ℝ × ℝ) ≃L[ℝ] F'} (P : P1WiPar τ ρ v₀) (P' : P1WiPar τ' ρ' v₁)
    (h : τ v₀ = τ' v₁) {f : M → E} (hf : SobInvAt L k (f ∘ τ) v₀) :
    SobInvAt L' k (f ∘ τ') v₁ := by
  obtain ⟨h0, hev⟩ := P.change P' h
  have h1 := hf.comp (L₁ := L') (ψ := ρ ∘ τ') (φ := ρ' ∘ τ) (w := v₁) h0
    (hev.mono fun v hv => ⟨hv.1, hv.2.1, hv.2.2.1⟩)
  exact h1.congr (hev.mono fun v hv => congrArg f hv.2.2.2.1)


end Par

end GWMemoir
