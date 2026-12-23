import GWMemoir.P1Hf1
import GWMemoir.P1Hc3
import GWMemoir.P1Cls8
import GWMemoir.P1Zf2
import GWMemoir.P1Prop27

/-!
# The charts at a twisted nodal centre: the area

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9.  The class of
the maps of the charts of `P1Hf1`.

* `p1hf_regular_null`: almost every point of the stereographic chart is a regular value of a map of
  class `C¹`;
* `p1hf_area_inl`, `p1hf_area_inr`: the area on a component of `S² ⊔ S²` is the area of the
  restriction to the sphere;
* **`p1hf_area_glue`**: if a map `V` of the sphere is `f` on an open set, `g ∘ Θ` on a second open
  set, `Θ` a holomorphic automorphism, and all other values of `V`, `f`, `g` lie in a closed set
  which is not all of `S²`, then `∫ V*ω = ∫ f*ω + ∫ g*ω`;
* **`p1hf_area_centre`**: the area of the glued map at the centre is the sum of the areas of the
  twisted centre on the two spheres;
* **`p1hf_area_near`**: two admissible maps which are never antipodal have the same area.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. Regular values -/

section Sard

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2}

/-- **Almost every point is a regular value** of a map of class `C¹`, in the stereographic
chart. -/
theorem p1hf_regular_null (hu : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 u y) :
    ∃ N : Set E2, volume N = 0 ∧ ∀ w ∉ N, ∀ C : Set X.S, P1hcRegVal X u C (p1soTau w) := by
  classical
  obtain ⟨ρ, s, hsupp, h1, -⟩ := p1na_surfaceIntegral_eq_sum X
  set R := (holChart 1 (by norm_num)).source with hR
  set K : X.S → Set E2 := fun i => {v | v ∈ (extChartAt 𝓘(ℝ, E2) i).target ∧
    u (X.areaPt i v) ∈ R ∧ ¬ Injective (p1soDu X u (X.areaPt i v))} with hK
  refine ⟨⋃ i ∈ s, (fun v => p1soPsi (u (X.areaPt i v))) '' K i, ?_, fun w hw C y _ hy => ⟨?_, ?_⟩⟩
  · refine (measure_biUnion_null_iff s.countable_toSet).2 fun i _ => ?_
    choose! A hA hDA _ _ using fun v (hv : v ∈ K i) =>
      p1hc_dens hv.1 ((hu _).mdifferentiableAt one_ne_zero) hv.2.1
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun v hv => (hA v hv).hasFDerivWithinAt) fun v hv => ?_
    by_contra hd
    refine hv.2.2 fun a b hab => ?_
    obtain ⟨a', rfl⟩ := p1hc_areaT_surj hv.1 a
    obtain ⟨b', rfl⟩ := p1hc_areaT_surj hv.1 b
    rw [← hDA v hv, ← hDA v hv] at hab
    rw [p1hc_inj_of_det hd (p1hc_DTau_inj _ hab)]
  · exact Eventually.of_forall hu
  · by_contra hni
    obtain ⟨i, hi, hne⟩ : ∃ i ∈ s, ρ i y ≠ 0 := by
      by_contra h
      push Not at h
      have := h1 y
      rw [Finset.sum_eq_zero h] at this
      exact zero_ne_one this
    have hys : y ∈ (extChartAt 𝓘(ℝ, E2) i).source := hsupp i (subset_tsupport _ hne)
    have e := NodalSurface.areaPt_extChartAt (X := X) hys
    refine hw (mem_iUnion₂.2 ⟨i, hi, extChartAt 𝓘(ℝ, E2) i y,
      ⟨(extChartAt 𝓘(ℝ, E2) i).map_source hys, ?_, ?_⟩, ?_⟩)
    · rw [e, hy]; exact p1so_tau_mem w
    · rw [e]; exact hni
    · change p1soPsi (u (X.areaPt i _)) = w
      rw [e, hy, p1so_psi_tau]

/-- A map of class `C¹` is admissible for the degree. -/
lemma p1hf_adm (hu : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 u y) : P1jcAdm X u :=
  ⟨∅, continuous_subtype_val.comp (continuous_iff_continuousAt.2 fun y => (hu y).continuousAt),
    fun q _ => ((contMDiff_coe_sphere (n := 2) (m := 1)) (u q)).comp q (hu q),
    fun _ h => absurd h (Finset.notMem_empty _)⟩

/-- An open non-empty set of values contains a point of the stereographic chart off a null set. -/
lemma p1hf_exists_value {O : Set S2} (hO : IsOpen O) (hne : O.Nonempty) {N : Set E2}
    (hN : volume N = 0) : ∃ w, w ∉ N ∧ p1soTau w ∈ O := by
  obtain ⟨z, hz, hz2⟩ : ∃ z ∈ O, z ∈ (holChart 1 (by norm_num)).source := by
    have : Nontrivial S2 := ⟨⟨pt 0, pt 2, pt0_ne_pt2⟩⟩
    have hd : Dense ((({pt 2} : Finset S2) : Set S2)ᶜ) := by
      have := (dense_univ (X := S2)).sdiff_finset {pt 2}
      rwa [← compl_eq_univ_sdiff] at this
    obtain ⟨z, hz, hz'⟩ := hd.inter_open_nonempty O hO hne
    refine ⟨z, hz, ?_⟩
    have h1 : z ≠ pt 2 := by simpa using hz'
    change (1 : ℝ) * (z : E3) 2 ≠ 1
    intro h2
    refine h1 (Subtype.ext ?_)
    have h3 := S2_sq z
    have h4 : (z : E3) 2 = 1 := by linarith
    have h5 : (z : E3) 0 = 0 := by nlinarith [sq_nonneg ((z : E3) 0), sq_nonneg ((z : E3) 1)]
    have h6 : (z : E3) 1 = 0 := by nlinarith [sq_nonneg ((z : E3) 0), sq_nonneg ((z : E3) 1)]
    ext i
    fin_cases i
    · simpa [pt] using h5
    · simpa [pt] using h6
    · simpa [pt] using h4
  have hU : IsOpen (p1soTau ⁻¹' O) := hO.preimage p1so_continuous_tau
  have hUne : (p1soTau ⁻¹' O).Nonempty := ⟨p1soPsi z, by
    rw [mem_preimage, p1so_tau_psi hz2]; exact hz⟩
  by_contra h
  push Not at h
  have hsub : p1soTau ⁻¹' O ⊆ N := fun w hw => by
    by_contra h'
    exact h w h' hw
  exact (hU.measure_pos volume hUne).ne' (measure_mono_null hsub hN)

end Sard

/-! ## 2. The components of `S² ⊔ S²` -/

section Two

/-- The sphere with the standard structure, without marked points. -/
local notation "𝕊" => p1jcSph jStd

variable {v : twoSpheres.S → S2} (hv : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 v y)

lemma p1hf_conn (x : S2) : connectedComponent (α := (𝕊).S) x = univ :=
  PreconnectedSpace.connectedComponent_eq_univ (X := S2) x

/-- The area over the sphere as a degree. -/
lemma p1hf_area_deg {f : S2 → S2} (hf : P1jcAdm 𝕊 f) (hfc : Continuous f) {q : S2}
    (hq : q ∈ (holChart 1 (by norm_num)).source) (hr : P1hcRegVal 𝕊 f univ q) {F : Finset S2}
    (hF : ∀ y, y ∈ F ↔ f y = q) (x : S2) :
    (𝕊).area omS2 f x = ((∑ y ∈ F, (p1hcSgn 𝕊 f y : ℤ) : ℤ) : ℝ) * p1soA := by
  rw [← p1jc_T_one 𝕊 f x, p1hf_conn]
  exact p1hc_degree (X := 𝕊) hf hfc isOpen_univ isClosed_univ hq hr fun y => by
    rw [hF]; exact ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩

/-- **The area on a component which is a copy of the sphere**: for an injective map `ι` of the
sphere onto a component, along which the differentials and the complex structures agree. -/
theorem p1hf_area_comp {m : ℕ} (X : NodalSurface m) {v : X.S → S2}
    (hv : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 v y) {ι : S2 → X.S} (hι : Injective ι)
    (hιc : Continuous ι) (y : S2) (hC : connectedComponent (ι y) = range ι)
    (hl : ∀ z : S2, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (fun z => v (ι z)) z)
    (hD : ∀ z : S2, p1soDu X v (ι z) = p1soDu 𝕊 (fun z => v (ι z)) z)
    (hJ : ∀ z : S2, (X.j.J (ι z) : E2 →L[ℝ] E2) = jStdMap z) :
    X.area omS2 v (ι y) = (𝕊).area omS2 (fun z => v (ι z)) y := by
  classical
  obtain ⟨N, hN, hreg⟩ := p1hf_regular_null hv
  obtain ⟨w, hw, -⟩ := p1hf_exists_value isOpen_univ ⟨pt 0, mem_univ _⟩ hN
  have hvc : Continuous v := continuous_iff_continuousAt.2 fun y => (hv y).continuousAt
  have hr' : P1hcRegVal 𝕊 (fun z => v (ι z)) univ (p1soTau w) := fun z _ hz =>
    ⟨Eventually.of_forall hl, by
      rw [← hD]; exact (hreg w hw univ (ι z) (mem_univ _) hz).2⟩
  have hq := p1so_tau_mem w
  have hf := p1hc_fib_finite (X := 𝕊) (hvc.comp hιc) isClosed_univ hq hr'
  have h1 := p1hf_area_deg (p1hf_adm (X := 𝕊) hl) (hvc.comp hιc) hq hr'
    (F := hf.toFinset) (fun z => hf.mem_toFinset.trans ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩) y
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have h2 := p1hc_degree (X := X) (p1hf_adm hv) hvc
    (isOpen_connectedComponent (x := ι y)) isClosed_connectedComponent hq
    (hreg w hw _) (F := hf.toFinset.image ι) (fun z => by
      rw [hC, Finset.mem_image]
      constructor
      · rintro ⟨z', hz', rfl⟩
        exact ⟨⟨z', rfl⟩, (hf.mem_toFinset.1 hz').2⟩
      · rintro ⟨⟨z', rfl⟩, hz'⟩
        exact ⟨z', hf.mem_toFinset.2 ⟨mem_univ _, hz'⟩, rfl⟩)
  rw [p1jc_T_one] at h2
  rw [h1, h2, Finset.sum_image fun a _ b _ h => hι h]
  refine congrArg (fun n : ℤ => (n : ℝ) * p1soA) (Finset.sum_congr rfl fun z _ => ?_)
  rw [p1hcSgn, p1hcSgn, hD]
  exact congrArg (fun J : E2 →L[ℝ] E2 => ((SignType.sign (omS2.form (v (ι z))
    (p1soDu 𝕊 (fun z => v (ι z)) z (areaE 0)) (p1soDu 𝕊 (fun z => v (ι z)) z (J (areaE 0)))) :
      SignType) : ℤ)) (hJ z)

include hv in
/-- **The area on the main sphere** is the area of the restriction. -/
theorem p1hf_area_inl (y : S2) :
    twoSpheres.area omS2 v (Sum.inl y) = (𝕊).area omS2 (fun z => v (Sum.inl z)) y :=
  p1hf_area_comp twoSpheres hv (ι := fun z => (Sum.inl z : S22)) Sum.inl_injective continuous_inl y
    (connectedComponent_inl y) (fun z => contMDiffAt_inl_iff.1 (hv (Sum.inl z)))
    (fun z => mfderiv_inl (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) v z) fun _ => rfl

include hv in
/-- **The area on the ghost sphere** is the area of the restriction. -/
theorem p1hf_area_inr (y : S2) :
    twoSpheres.area omS2 v (Sum.inr y) = (𝕊).area omS2 (fun z => v (Sum.inr z)) y :=
  p1hf_area_comp twoSpheres hv (ι := fun z => (Sum.inr z : S22)) Sum.inr_injective continuous_inr y
    (connectedComponent_inr y) (fun z => contMDiffAt_inr_iff.1 (hv (Sum.inr z)))
    (fun z => mfderiv_inr (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) v z) fun _ => rfl

/-! ## 3. The area of a glued map -/

/-- A holomorphic automorphism as an isomorphism of the sphere without marked points. -/
def p1hfIso (Φ : HolAutS2) : (𝕊).Iso 𝕊 where
  φ := p1MAutDiffeo Φ
  holo x := ContinuousLinearMap.ext fun v => (Φ.holo x v).symm
  marked i := i.elim0
  nodes := image_empty _

lemma p1hfIso_φ (Φ : HolAutS2) (y : S2) : (p1hfIso Φ).φ y = Φ.φ y := rfl

/-- **The area of a glued map.**  Let `V = f` on the open set `U₁` and `V = g ∘ Θ` on the open set
`U₂`, `U₁ ∩ U₂ = ∅`, and let the other values of `V`, `f`, `g` lie in the closed set `K ≠ S²`.  Then
`∫ V*ω = ∫ f*ω + ∫ g*ω`. -/
theorem p1hf_area_glue {f g V : S2 → S2} (hf : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 f y)
    (hg : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 g y) (hV : P1jcAdm 𝕊 V) (hVc : Continuous V)
    (Θ : HolAutS2) {K U₁ U₂ : Set S2} (hK : IsClosed K) (hK' : Kᶜ.Nonempty) (hU₁ : IsOpen U₁)
    (hU₂ : IsOpen U₂) (hd : Disjoint U₁ U₂) (h1 : ∀ y ∈ U₁, V y = f y)
    (h2 : ∀ y ∈ U₂, V y = g (Θ.φ y)) (h3 : ∀ y, y ∉ U₁ → y ∉ U₂ → V y ∈ K)
    (h4 : ∀ y, y ∉ U₁ → f y ∈ K) (h5 : ∀ y, y ∉ U₂ → g (Θ.φ y) ∈ K) (x : S2) :
    (𝕊).area omS2 V x = (𝕊).area omS2 f x + (𝕊).area omS2 g x := by
  classical
  obtain ⟨N₁, hN₁, hr₁⟩ := p1hf_regular_null (X := 𝕊) hf
  obtain ⟨N₂, hN₂, hr₂⟩ := p1hf_regular_null (X := 𝕊) hg
  obtain ⟨w, hw, hwK⟩ := p1hf_exists_value hK.isOpen_compl hK' (measure_union_null hN₁ hN₂)
  have hq := p1so_tau_mem w
  set q := p1soTau w with hqdef
  have hrf := hr₁ w (fun h => hw (Or.inl h)) univ
  have hrg := hr₂ w (fun h => hw (Or.inr h)) univ
  have hrg' := p1hc_regVal_comp (p1hfIso Θ) hrg
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun y => (hf y).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun y => (hg y).continuousAt
  have ev1 : ∀ y ∈ U₁, V =ᶠ[𝓝 y] f := fun y hy => by
    filter_upwards [hU₁.mem_nhds hy] with z hz using h1 z hz
  have ev2 : ∀ y ∈ U₂, V =ᶠ[𝓝 y] fun z => g ((p1hfIso Θ).φ z) := fun y hy => by
    filter_upwards [hU₂.mem_nhds hy] with z hz using h2 z hz
  have hrV : P1hcRegVal 𝕊 V univ q := fun y _ hy => by
    by_cases hy1 : y ∈ U₁
    · obtain ⟨a, b⟩ := hrf y (mem_univ _) ((h1 y hy1).symm.trans hy)
      constructor
      · filter_upwards [a, (ev1 y hy1).eventuallyEq_nhds] with z hz hz'
        exact hz.congr_of_eventuallyEq hz'
      · have e : p1soDu 𝕊 V y = p1soDu 𝕊 f y := (ev1 y hy1).mfderiv_eq
        rw [e]; exact b
    · by_cases hy2 : y ∈ U₂
      · obtain ⟨a, b⟩ := hrg' y (mem_univ _) ((h2 y hy2).symm.trans hy)
        constructor
        · filter_upwards [a, (ev2 y hy2).eventuallyEq_nhds] with z hz hz'
          exact hz.congr_of_eventuallyEq hz'
        · have e : p1soDu 𝕊 V y = p1soDu 𝕊 (fun z => g ((p1hfIso Θ).φ z)) y :=
            (ev2 y hy2).mfderiv_eq
          rw [e]; exact b
      · exact absurd (h3 y hy1 hy2) (by rw [hy]; exact hwK)
  have fF := p1hc_fib_finite (X := 𝕊) hfc isClosed_univ hq hrf
  have fG := p1hc_fib_finite (X := 𝕊) hgc isClosed_univ hq hrg
  have mF : ∀ z, z ∈ fF.toFinset ↔ f z = q := fun z =>
    fF.mem_toFinset.trans ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have mG : ∀ z, z ∈ fG.toFinset ↔ g z = q := fun z =>
    fG.mem_toFinset.trans ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  have inF : ∀ z, f z = q → z ∈ U₁ := fun z hz => by
    by_contra h
    exact absurd (h4 z h) (by rw [hz]; exact hwK)
  have inG : ∀ z, g (Θ.φ z) = q → z ∈ U₂ := fun z hz => by
    by_contra h
    exact absurd (h5 z h) (by rw [hz]; exact hwK)
  have hdis : Disjoint fF.toFinset (fG.toFinset.image Θ.ψ) := by
    rw [Finset.disjoint_left]
    rintro z hz hz'
    obtain ⟨z', hz₂, rfl⟩ := Finset.mem_image.1 hz'
    refine Set.disjoint_left.1 hd (inF _ ((mF _).1 hz)) (inG _ ?_)
    rw [Θ.right]; exact (mG _).1 hz₂
  have aV := p1hf_area_deg hV hVc hq hrV (F := fF.toFinset ∪ fG.toFinset.image Θ.ψ) (fun z => by
    rw [Finset.mem_union, Finset.mem_image, mF]
    constructor
    · rintro (hz | ⟨z', hz', rfl⟩)
      · rw [h1 z (inF z hz)]; exact hz
      · have h' : g (Θ.φ (Θ.ψ z')) = q := by rw [Θ.right]; exact (mG _).1 hz'
        rw [h2 _ (inG _ h')]; exact h'
    · intro hz
      by_cases hz1 : z ∈ U₁
      · exact Or.inl ((h1 z hz1).symm.trans hz)
      · by_cases hz2 : z ∈ U₂
        · exact Or.inr ⟨Θ.φ z, (mG _).2 ((h2 z hz2).symm.trans hz), Θ.left z⟩
        · exact absurd (h3 z hz1 hz2) (by rw [hz]; exact hwK)) x
  rw [aV, p1hf_area_deg (p1hf_adm (X := 𝕊) hf) hfc hq hrf mF x,
    p1hf_area_deg (p1hf_adm (X := 𝕊) hg) hgc hq hrg mG x, ← add_mul, ← Int.cast_add]
  congr 2
  rw [Finset.sum_union hdis, Finset.sum_image fun a _ b _ h => by
    rw [← Θ.right a, h, Θ.right]]
  congr 1
  · refine Finset.sum_congr rfl fun z hz => ?_
    have hz1 := inF z ((mF z).1 hz)
    have e : p1soDu 𝕊 V z = p1soDu 𝕊 f z := (ev1 z hz1).mfderiv_eq
    rw [p1hcSgn, p1hcSgn, e, h1 z hz1]
  · refine Finset.sum_congr rfl fun z hz => ?_
    have hz2 : Θ.ψ z ∈ U₂ := inG _ (by rw [Θ.right]; exact (mG z).1 hz)
    have e : p1soDu 𝕊 V (Θ.ψ z) = p1soDu 𝕊 (fun z => g ((p1hfIso Θ).φ z)) (Θ.ψ z) :=
      (ev2 _ hz2).mfderiv_eq
    have e2 : V (Θ.ψ z) = g ((p1hfIso Θ).φ (Θ.ψ z)) := h2 _ hz2
    have h6 := p1hc_sgn_comp (p1hfIso Θ) (v := g) (z := Θ.ψ z)
      ((hg _).mdifferentiableAt one_ne_zero)
    have e3 : (p1hfIso Θ).φ (Θ.ψ z) = z := Θ.right z
    rw [e3] at h6
    rw [← h6, p1hcSgn, p1hcSgn, e, e2]

end Two

/-! ## 4. Comparison of areas -/

section Near

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2} {δ : ℝ}

/-- **Decay at a nodal point** of a map with the regularity of a stable map. -/
theorem p1hf_decay (hu : P1jcReg X 3 δ u) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi) {x : X.S}
    (hx : x ∈ X.nodalPts) (q : S2) (hq : u x ∈ (extChartAt 𝓘(ℝ, E2) q).source) :
    AreaPDecayAt ((fun z => extChartAt 𝓘(ℝ, E2) q (u z)) ∘ X.areaPt x)
      (extChartAt 𝓘(ℝ, E2) x x) := by
  obtain ⟨p, hp, hxp⟩ := hx
  obtain ⟨φ, hφ, s₀, hs, hH⟩ := hu.nodal p hp x hxp
  have hφs := p1zf_holChart_smooth hφ
  set q₀ := u x with hq₀
  have h0t : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  have hs0 : φ.symm 0 = x := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  set S : Set ℂ := φ.target ∩ φ.symm ⁻¹' (u ⁻¹' (extChartAt 𝓘(ℝ, E2) q₀).source) with hS
  have hSo : IsOpen S := φ.symm.isOpen_inter_preimage
    ((isOpen_extChartAt_source q₀).preimage hu.continuous)
  have h0S : (0 : ℂ) ∈ S := ⟨h0t, by
    rw [mem_preimage, mem_preimage, hs0]; exact mem_extChartAt_source _⟩
  set f : ℂ → E2 := fun w => extChartAt 𝓘(ℝ, E2) q₀ (u (φ.symm w)) with hf
  have hfS : ContinuousOn f S := (continuousOn_extChartAt q₀).comp
    (hu.continuous.comp_continuousOn (φ.continuousOn_symm.mono inter_subset_left)) fun w hw => hw.2
  -- a punctured disc without nodal points
  have hfinN : (X.nodalPts \ {x}).Finite := X.finite_nodalPts.subset sdiff_subset
  have hev : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ S ∧ φ.symm w ∉ X.nodalPts \ {x} := by
    refine (hSo.eventually_mem h0S).and ((φ.continuousAt_symm h0t).preimage_mem_nhds
      (hfinN.isClosed.isOpen_compl.mem_nhds ?_))
    rw [hs0]
    exact fun h => h.2 rfl
  obtain ⟨r₁, hr₁, hrS⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hC1 : ∀ w : ℂ, w ≠ 0 → ‖w‖ < r₁ → ContDiffAt ℝ 1 f w := by
    intro w hw0 hwr
    obtain ⟨hwS, hwN⟩ := hrS w (by rwa [mem_ball_zero_iff])
    have hnn : φ.symm w ∉ X.nodalPts := fun h => hwN ⟨h, fun h' => hw0 (by
      have h'' : φ.symm w = x := h'
      rw [← φ.right_inv hwS.1, h'', hφ.2.1])⟩
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) 1 (fun w => u (φ.symm w)) w :=
      (p1hc_reg_C1 le_rfl hu _ hnn).comp w ((hφs.smooth_symm w hwS.1).of_le (by simp))
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, E2) q₀)
      (f := fun w => u (φ.symm w)) w
      (contMDiffAt_extChartAt' (n := 1) ((extChartAt_source 𝓘(ℝ, E2) q₀) ▸ hwS.2)) h1)
  have hdec : AreaPDecayAt f 0 :=
    areaQ_decayAt_of_polar_local hSo hfS h0S (fun p hp => ⟨(hs p hp).1, (hs p hp).2⟩) hr₁
      (fun w hw => (hrS w hw).1) hC1 hδ hδ' fun ℓ => by
        have := hH ℓ
        convert this using 1
        funext p
        simp only [areaPPolar, hf, hs0]
        rfl
  -- the coordinates of the surface
  set ψ := extChartAt 𝓘(ℝ, E2) x with hψ
  set τ : E2 → ℂ := fun y => φ (ψ.symm y) with hτ
  set σ : ℂ → E2 := fun w => ψ (φ.symm w) with hσ
  have hψx : ψ.symm (ψ x) = x := extChartAt_to_inv x
  have hsymm : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ ψ.symm (ψ x) :=
    (contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt (extChartAt_target_mem_nhds x)
  have hτs : ContDiffAt ℝ 1 τ (ψ x) := by
    refine contMDiffAt_iff_contDiffAt.1 ((ContMDiffAt.comp (ψ x) ?_ hsymm).of_le (by simp))
    rw [hψx]; exact hφs.smooth x hφ.1
  have hσs : ContDiffAt ℝ 1 σ 0 := by
    refine contMDiffAt_iff_contDiffAt.1 ((ContMDiffAt.comp (0 : ℂ) ?_
      (hφs.smooth_symm 0 h0t)).of_le (by simp))
    rw [hs0]; exact contMDiffAt_extChartAt
  have hτ0 : τ (ψ x) = 0 := by simp only [hτ, hψx]; exact hφ.2.1
  have hsrc : ∀ᶠ y in 𝓝 (ψ x), ψ.symm y ∈ φ.source :=
    hsymm.continuousAt.preimage_mem_nhds (by rw [hψx]; exact φ.open_source.mem_nhds hφ.1)
  have hστ : ∀ᶠ y in 𝓝 (ψ x), σ (τ y) = y := by
    filter_upwards [hsrc, extChartAt_target_mem_nhds (I := 𝓘(ℝ, E2)) x] with y hy hyt
    simp only [hσ, hτ, φ.left_inv hy]
    exact ψ.right_inv hyt
  have h1 : AreaPDecayAt (f ∘ τ) (ψ x) := hdec.comp hτs hσs hτ0 hστ
  -- the chart of the target
  have hf0 : f (τ (ψ x)) = extChartAt 𝓘(ℝ, E2) q₀ q₀ := by
    rw [hτ0]; simp only [hf, hs0]; rfl
  have hfc : ContinuousAt (f ∘ τ) (ψ x) := by
    refine ContinuousAt.comp (g := f) ?_ hτs.continuousAt
    rw [hτ0]
    exact hfS.continuousAt (hSo.mem_nhds h0S)
  set τ' : E2 → E2 := fun v => extChartAt 𝓘(ℝ, E2) q ((extChartAt 𝓘(ℝ, E2) q₀).symm v) with hτ'
  have hτ's : ContDiffAt ℝ 1 τ' ((f ∘ τ) (ψ x)) := by
    rw [comp_apply, hf0]
    refine contMDiffAt_iff_contDiffAt.1 ((ContMDiffAt.comp _ ?_
      ((contMDiffOn_extChartAt_symm (n := ∞) q₀).contMDiffAt
        (extChartAt_target_mem_nhds q₀))).of_le (by simp))
    rw [extChartAt_to_inv]
    exact contMDiffAt_extChartAt' ((extChartAt_source 𝓘(ℝ, E2) q) ▸ hq)
  refine (p1zf_decay_postcomp h1 hfc hτ's).congr ?_
  have hsrc2 : ∀ᶠ y in 𝓝 (ψ x), u (ψ.symm y) ∈ (extChartAt 𝓘(ℝ, E2) q₀).source :=
    (hu.continuous.continuousAt.comp hsymm.continuousAt).preimage_mem_nhds (by
      rw [comp_apply, hψx]; exact extChartAt_source_mem_nhds q₀)
  filter_upwards [hsrc, hsrc2] with y hy hy2
  simp only [comp_apply, hf, hτ, hτ', φ.left_inv hy]
  rw [(extChartAt 𝓘(ℝ, E2) q₀).left_inv hy2]
  rfl

/-- **Two maps which are close have the same area**, the first with the regularity of a stable map,
the second of class `C¹` and with equal values at the nodal points of the component. -/
theorem p1hf_area_near (hu : P1jcReg X 3 δ u) (hδ : 0 < δ) (hδ' : δ ≤ 2 * Real.pi)
    {h : X.S → S2} (x : X.S) (hh : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 h y)
    (hd : ∀ y ∈ connectedComponent x, dist (u y) (h y) < 1)
    (hn : ∀ y ∈ X.nodalPts ∩ connectedComponent x, ∀ z ∈ X.nodalPts ∩ connectedComponent x,
      h y = h z) : X.area omS2 u x = X.area omS2 h x := by
  classical
  have hhc : Continuous h := continuous_iff_continuousAt.2 fun y => (hh y).continuousAt
  have hfin : (X.nodalPts ∩ connectedComponent x).Finite :=
    X.finite_nodalPts.subset inter_subset_left
  set P := hfin.toFinset with hP
  have hPm : ∀ p, p ∈ P ↔ p ∈ X.nodalPts ∩ connectedComponent x := fun p => hfin.mem_toFinset
  have hself : ∀ b : S2, 0 < inner ℝ (b : E3) (b : E3) := fun b => by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]; norm_num
  have hin : ∀ y ∈ connectedComponent x, 0 < inner ℝ ((h y : S2) : E3) ((u y : S2) : E3) :=
    fun y hy => by
      have h1 := hd y hy
      rw [Subtype.dist_eq, dist_eq_norm] at h1
      have h2 := norm_sub_sq_real ((u y : S2) : E3) ((h y : S2) : E3)
      rw [norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, real_inner_comm] at h2
      have h3 := norm_nonneg (((u y : S2) : E3) - ((h y : S2) : E3))
      nlinarith
  obtain ⟨b, hb⟩ : ∃ b : S2, ∀ p ∈ P, h p = b := by
    rcases P.eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
    · exact ⟨pt 0, fun p hp => absurd hp (by rw [h0]; exact Finset.notMem_empty p)⟩
    · exact ⟨h p₀, fun p hp => hn p ((hPm p).1 hp) p₀ ((hPm p₀).1 hp₀)⟩
  exact p1zf_area_comp_eq (X := X) (M := id) contMDiff_id injective_id (w := u) (h := h) x
    hu.continuous hhc (P := P) (fun p hp => ((hPm p).1 hp).2)
    (fun y hy hyP => p1hc_reg_C1 le_rfl hu y fun hN => hyP ((hPm y).2 ⟨hN, hy⟩))
    (fun p hp q hq => p1hf_decay hu hδ hδ' ((hPm p).1 hp).1 q hq) (fun y _ => hh y)
    (fun y hy he => by
      have h1 := hin y hy
      rw [he, coe_neg_sphere, inner_neg_right] at h1
      linarith [hself (h y)])
    (n := (b : E3)) (ne_zero_of_mem_unit_sphere b)
    (fun p hp => ⟨by
      have h1 := hin p ((hPm p).1 hp).2
      rwa [hb p hp] at h1, by rw [hb p hp]; exact hself b⟩)

end Near

/-! ## 5. The glued map at the centre -/

section Centre

local notation "𝕊" => p1jcSph jStd

variable {A : P1hdTw twoSpheres} {ρ : ℝ} {a : ℂ} {β : ℝ → ℝ}

/-- The glued section of the centre. -/
lemma p1hf_G_fold {y : S2} (hy : y ≠ -pt 2) :
    nodeSec_G β a (fun x => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1NFold x)) y =
      nodeSec_b β (glLength a) (nodeU_chart y) • extChartAt 𝓘(ℝ, E2) (pt 2 : S2) y := by
  have e0 : extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) = 0 := p1ng_phi_pt2
  unfold nodeSec_G
  rw [if_neg hy]
  split_ifs with h0
  · refine Eq.trans e0 ?_
    rw [h0, nodeSec_b, if_pos rfl, zero_smul]
  · change _ + _ • extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) = _
    rw [e0, smul_zero, add_zero]
    rfl

/-- On `|χ| ≤ |c(a)|/ρ` the glued centre is `e₂`. -/
lemma p1hf_fold_ghost (hβ : IsCutoff β) (hρ : Real.exp (-Real.pi * glLength a) ≤ ρ) {y : S2}
    (hy : y ≠ -pt 2) (h : ‖nodeU_chart y‖ ≤ ‖nodeSa_c a‖ / ρ) : p1NGl β a p1NFold y = pt 2 := by
  have hb : nodeSec_b β (glLength a) (nodeU_chart y) = 0 :=
    nodeSec_b_eq_zero hβ (h.trans (p1hf_c_div_le hρ))
  have e0 : extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (pt 2) = 0 := p1ng_phi_pt2
  unfold p1NGl
  rw [if_neg (by rw [hb]; rintro (h1 | h1); exacts [hy h1, zero_ne_one h1])]
  refine (congrArg (extChartAt 𝓘(ℝ, E2) (pt 2 : S2)).symm (p1hf_G_fold hy)).trans ?_
  rw [hb, zero_smul, ← e0]
  exact extChartAt_to_inv _

/-- The glued centre keeps the disc `|χ| ≤ ρ`. -/
lemma p1hf_fold_disc (hβ : IsCutoff β) {y : S2} (hy : y ≠ -pt 2) (h : ‖nodeU_chart y‖ ≤ ρ) :
    p1NGl β a p1NFold y ≠ -pt 2 ∧ ‖nodeU_chart (p1NGl β a p1NFold y)‖ ≤ ρ := by
  unfold p1NGl
  split_ifs with h1
  · exact ⟨hy, h⟩
  · have hne := p1ng_symm_ne (nodeSec_G β a
      (fun x => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (p1NFold x)) y)
    refine ⟨hne, ?_⟩
    have h2 := p1ng_norm_phi hne
    rw [p1ng_phi_symm] at h2
    have h4 := congrArg norm (p1hf_G_fold (β := β) (a := a) hy)
    rw [norm_smul, p1ng_norm_phi hy] at h4
    have hb := p1c7_b_mem hβ (glLength a) (nodeU_chart y)
    rw [Real.norm_of_nonneg hb.1] at h4
    have := norm_nonneg (nodeU_chart y)
    have h5 := h2.symm.trans h4
    have h6 := mul_le_mul_of_nonneg_right hb.2 (by positivity : 0 ≤ 2 * ‖nodeU_chart y‖)
    linarith

/-- **The area of the glued map at the centre** is the sum of the areas of the twisted centre on
the two spheres. -/
theorem p1hf_area_centre (hβ : IsCutoff β) (hA : P1hfFlat A ρ)
    (hρ : Real.exp (-Real.pi * glLength a) ≤ ρ) (hV : P1jcAdm 𝕊 (p1hfGl A β a p1NFold))
    (hVc : Continuous (p1hfGl A β a p1NFold)) (x : S2) :
    (𝕊).area omS2 (p1hfGl A β a p1NFold) x =
      twoSpheres.area omS2 (A.act p1NFold) (Sum.inl x) +
        twoSpheres.area omS2 (A.act p1NFold) (Sum.inr x) := by
  have hc : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) 1 (A.act p1NFold) y := fun y =>
    (A.act_smooth contMDiff_p1NFold y).of_le (by simp)
  rw [p1hf_area_inl hc, p1hf_area_inr hc]
  set c₀ := A.c (Sum.inl (pt 2)) with hc₀
  set D : Set S2 := {y : S2 | y ≠ -pt 2 ∧ ‖nodeU_chart y‖ ≤ ρ} with hD
  have hDc : IsClosed D := by
    convert p1ng_isClosed_disc (2 * ρ) using 1
    ext y
    simp only [hD, mem_ofPred_eq]
    refine and_congr_right fun hy => ?_
    rw [p1ng_norm_phi hy]; constructor <;> intro h <;> linarith
  have hcs := (contMDiff_p1Mob_left c₀).continuous
  have h2D : (pt 2 : S2) ∈ D := ⟨pt_ne_neg 2, by
    rw [← nodeSa_chi_symm_zero, nodeSa_chi_chi_symm, norm_zero]; exact hA.pos.le⟩
  have hc0 : 0 < ‖nodeSa_c a‖ := norm_pos_iff.2 (nodeSa_c_ne_zero a)
  refine p1hf_area_glue (fun z => contMDiffAt_inl_iff.1 (hc (Sum.inl z)))
    (fun z => contMDiffAt_inr_iff.1 (hc (Sum.inr z))) hV hVc (p1pqThAut a) (K := p1Mob c₀ '' D)
    (hDc.isCompact.image hcs).isClosed ⟨p1Mob c₀ (-pt 2), ?_⟩
    (p1hf_isOpen_far ρ) (p1hf_isOpen_disc (‖nodeSa_c a‖ / ρ)) ?_ ?_ ?_ ?_ ?_ ?_ x
  · rintro ⟨y, hy, e⟩
    exact hy.1 (p1Mob_injective c₀ e)
  · rw [Set.disjoint_left]
    rintro y (h1 | h1) ⟨h2, h3⟩
    · exact h2 h1
    · exact absurd (h1.trans h3) (not_lt.2 (p1hf_c_div_lt hρ).le)
  · intro y hy
    change p1Mob (p1hfC A a y) (p1NGl β a p1NFold y) = _
    rw [p1hfC_main hA hρ (hy.imp id fun h => ((p1hf_c_div_lt hρ).trans h).le)]
    refine congrArg (p1Mob _) (p1NGl_of_far hβ a p1NFold (y := y) ?_)
    by_cases h : y = -pt 2
    · exact Or.inl h
    · right
      rw [p1ng_norm_phi h]
      have := hy.resolve_left h
      linarith
  · intro y hy
    change p1Mob (p1hfC A a y) (p1NGl β a p1NFold y) = _
    rw [p1hfC_ghost hA hy.1 (hy.2.trans (p1hf_c_div_lt hρ)).le,
      p1hf_fold_ghost hβ hρ hy.1 hy.2.le]
    rfl
  · intro y h1 h2
    have hy : y ≠ -pt 2 := fun e => h1 (Or.inl e)
    have h3 : ‖nodeU_chart y‖ ≤ ρ := not_lt.1 fun e => h1 (Or.inr e)
    have h4 : ‖nodeSa_c a‖ / ρ ≤ ‖nodeU_chart y‖ := not_lt.1 fun e => h2 ⟨hy, e⟩
    change p1Mob (p1hfC A a y) (p1NGl β a p1NFold y) ∈ _
    rw [p1hfC_mid hA hρ hy h4 h3]
    exact ⟨_, p1hf_fold_disc hβ hy h3, rfl⟩
  · intro y h1
    have hy : y ≠ -pt 2 := fun e => h1 (Or.inl e)
    have h3 : ‖nodeU_chart y‖ ≤ ρ := not_lt.1 fun e => h1 (Or.inr e)
    change p1Mob (A.c (Sum.inl y)) (p1NFold (Sum.inl y)) ∈ _
    rw [hA.main y hy h3, p1NFold_inl]
    exact ⟨y, ⟨hy, h3⟩, rfl⟩
  · intro y h1
    have h3 : p1cgTheta a y ≠ -pt 2 ∧ ‖nodeU_chart (p1cgTheta a y)‖ ≤ ρ := by
      by_cases hy : y = -pt 2
      · have e : p1cgTheta a y = pt 2 := by
          rw [hy, p1cgTheta, gwIso_R_neg_pt2]; exact p1cgSc_pt2 a
        rw [e]; exact h2D
      · have h4 : ‖nodeSa_c a‖ / ρ ≤ ‖nodeU_chart y‖ := not_lt.1 fun e => h1 ⟨hy, e⟩
        have hpos : 0 < ‖nodeU_chart y‖ := lt_of_lt_of_le (div_pos hc0 hA.pos) h4
        have h0 := norm_pos_iff.1 hpos
        refine ⟨p1hf_theta_ne h0 hy, ?_⟩
        rw [p1hf_norm_theta h0 hy, div_le_iff₀ hpos]
        rwa [div_le_iff₀ hA.pos, mul_comm] at h4
    change p1Mob (A.c (Sum.inr (p1cgTheta a y))) (p1NFold (Sum.inr (p1cgTheta a y))) ∈ _
    rw [hA.ghost _ h3.1 h3.2, p1NFold_inr]
    exact ⟨pt 2, h2D, rfl⟩

end Centre

end GWMemoir
