import GWMemoir.P1UnT3
import GWMemoir.P1UnT4
import GWMemoir.P1Sol10

/-!
# The uniformization theorem in genus zero, from the existence of dipole potentials

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12: the domain
components of the solutions of the class `[ℙ¹]`.

A function `f`, holomorphic on `C \ {p}` with a simple pole at `p`, is a holomorphic map
`p1utMap : S → S²`, constant on the other components, with `p` as the only preimage of `e₂` in `C`
and with injective differential at `p`.  By `p1ut_injOn` it is injective on `C`, and its inverse is
a biholomorphic parametrization of `C` by `(S², jStd)`.

* `p1ut_smooth_of_chart`: a map which is `σ_s⁻¹ ∘ h` with `h` holomorphic is holomorphic;
* `p1ut_map_hol`, `p1ut_map_inj`: the map `p1utMap` is holomorphic, and injective on `C`;
* `p1ut_par_of_pot`: a component of genus zero with the two dipole potentials at a point is a
  standard sphere;
* **`p1ut_unif`**: `P1uaMain → P1soUnif`: the uniformization theorem in genus zero from the
  existence theorem for dipoles; `p1ut_unif_at`: the same for one surface.
* `p1ut_std_hyps`: the hypotheses of `p1ut_par_of_pot` hold together on the standard sphere.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Complex (I)

noncomputable section

namespace GWMemoir

variable {m : ℕ} {X : NodalSurface m}

/-! ## 1. Maps given in the charts of `S²` -/

section Chart

variable {s : ℝ} (hs : s ^ 2 = 1) {u : X.S → S2} {h : X.S → ℂ} {y : X.S}

/-- A map which near `y` is `σ_s⁻¹ ∘ h` with `h` holomorphic is smooth and holomorphic at `y`. -/
theorem p1ut_smooth_of_chart (hh : P1uaHolAt X h y)
    (hu : u =ᶠ[𝓝 y] fun x => (holChart s hs).symm (h x)) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u y ∧ P1soHoloAt X u y := by
  have huy : u y = (holChart s hs).symm (h y) := hu.self_of_nhds
  have hc : ContinuousAt u y := by
    have h1 : ContinuousAt (fun x => (holChart s hs).symm (h x)) y :=
      ContinuousAt.comp (g := (holChart s hs).symm)
        (contMDiff_holChart_symm s hs).continuous.continuousAt hh.continuousAt
    exact h1.congr hu.symm
  obtain ⟨φ, hφ, hy, hg⟩ := hh
  refine p1so_of_read hφ hs hy hc (by rw [huy]; exact holChart_symm_mem s hs _) ?_
  have h2 : (fun z => h (φ.symm z)) =ᶠ[𝓝 (φ y)] p1soRead φ hs u := by
    filter_upwards [p1ua_comp_symm hy hu] with z hz
    rw [p1soRead, hz, holChart_holChart_symm]
  filter_upwards [(hg.congr h2).eventually_analyticAt] with z hz using hz.differentiableAt

/-- In the situation of `p1ut_smooth_of_chart` the differential of `u` is injective where the
derivative of `h` is not zero. -/
theorem p1ut_inj_of_chart (hol : P1soHol X u) {φ : OpenPartialHomeomorph X.S ℂ}
    (hφ : P1soHolChart X φ) (hy : y ∈ φ.source)
    (hu : u =ᶠ[𝓝 y] fun x => (holChart s hs).symm (h x))
    (hd : deriv (fun z => h (φ.symm z)) (φ y) ≠ 0) : Injective (p1soDu X u y) := by
  have huy : u y = (holChart s hs).symm (h y) := hu.self_of_nhds
  have h2 : (fun z => h (φ.symm z)) =ᶠ[𝓝 (φ y)] p1soRead φ hs u := by
    filter_upwards [p1ua_comp_symm hy hu] with z hz
    rw [p1soRead, hz, holChart_holChart_symm]
  rw [h2.deriv_eq] at hd
  have h3 := p1so_inj_of_deriv hφ hs hol (φ.map_source hy)
    (by rw [φ.left_inv hy, huy]; exact holChart_symm_mem s hs _) hd
  rwa [φ.left_inv hy] at h3

end Chart

/-! ## 2. The map of a function with a simple pole -/

open Classical in
/-- The map `S → S²` of a function `f` on `C \ {p}`: `σ₁⁻¹ ∘ f` there, and `e₂` elsewhere. -/
def p1utMap (X : NodalSurface m) (p : X.S) (f : X.S → ℂ) (x : X.S) : S2 :=
  if x ∈ connectedComponent p ∧ x ≠ p then sig.symm (f x) else pt 2

lemma p1ut_sig_ne (w : ℂ) : sig.symm w ≠ pt 2 := fun h => by
  have h4 : sig.symm w ∈ sig.source := holChart_symm_mem 1 _ w
  rw [h, p1cls_mem_source] at h4
  exact h4 (by simp [pt])

lemma p1ut_neg_zero : (holChart (-1) (by norm_num)).symm 0 = pt 2 := by
  rw [← holChart_neg_pt2]
  exact (holChart (-1) (by norm_num)).left_inv pt2_mem_holChart_neg_source

section Map

variable {p : X.S} {φ : OpenPartialHomeomorph X.S ℂ} {f G : X.S → ℂ} {c : ℂ}

lemma p1ut_map_eq {x : X.S} (hx : x ∈ connectedComponent p) (h : p1utMap X p f x = pt 2) :
    x = p := by
  by_contra hne
  rw [p1utMap, if_pos ⟨hx, hne⟩] at h
  exact p1ut_sig_ne _ h

lemma p1ut_map_p : p1utMap X p f p = pt 2 := by
  rw [p1utMap, if_neg fun h => h.2 rfl]

/-- Near the pole the map is `σ₋₁⁻¹ ∘ (φ/(c + φ G))`. -/
lemma p1ut_map_pole (hp : p ∈ φ.source) (hp0 : φ p = 0) (hc : c ≠ 0) (hG : P1uaHolAt X G p)
    (hf : ∀ᶠ x in 𝓝[≠] p, f x = c / φ x + G x) :
    p1utMap X p f =ᶠ[𝓝 p] fun x =>
      (holChart (-1) (by norm_num)).symm (φ x / (c + φ x * G x)) := by
  have h1 : ∀ᶠ x in 𝓝 p, c + φ x * G x ≠ 0 := by
    have h2 : ContinuousAt (fun x => c + φ x * G x) p :=
      continuousAt_const.add ((φ.continuousAt hp).mul hG.continuousAt)
    exact h2.eventually_ne (by rw [hp0, zero_mul, add_zero]; exact hc)
  filter_upwards [h1, eventually_nhdsWithin_iff.1 hf, φ.open_source.mem_nhds hp,
    (p1ut_isOpen_comp X p).mem_nhds mem_connectedComponent] with x h3 h4 h5 h6
  rcases eq_or_ne x p with rfl | hne
  · rw [p1ut_map_p, hp0, zero_div, p1ut_neg_zero]
  · have h7 : φ x ≠ 0 := fun h7 => hne (φ.injOn h5 hp (h7.trans hp0.symm))
    rw [p1utMap, if_pos ⟨h6, hne⟩, tau_neg_eq (div_ne_zero h7 h3), h4 hne, inv_div]
    congr 1
    field_simp

variable (hφ : P1soHolChart X φ) (hp : p ∈ φ.source) (hp0 : φ p = 0) (hc : c ≠ 0)
  (hfh : ∀ y ∈ connectedComponent p, y ≠ p → P1uaHolAt X f y) (hG : P1uaHolAt X G p)
  (hf : ∀ᶠ x in 𝓝[≠] p, f x = c / φ x + G x)

include hφ hp hp0 hc hG in
/-- The function `φ/(c + φ G)` read in the chart has the derivative `1/c` at `0`. -/
lemma p1ut_pole_read : AnalyticAt ℂ (fun z => φ (φ.symm z) / (c + φ (φ.symm z) * G (φ.symm z)))
      (φ p) ∧ deriv (fun z => φ (φ.symm z) / (c + φ (φ.symm z) * G (φ.symm z))) (φ p) ≠ 0 := by
  have h1 := hG.read hφ hp
  have hden : AnalyticAt ℂ (fun z => c + z * G (φ.symm z)) (φ p) :=
    analyticAt_const.add (analyticAt_id.mul h1)
  have hne : c + φ p * G (φ.symm (φ p)) ≠ 0 := by rw [hp0, zero_mul, add_zero]; exact hc
  have he : (fun z => z / (c + z * G (φ.symm z))) =ᶠ[𝓝 (φ p)]
      fun z => φ (φ.symm z) / (c + φ (φ.symm z) * G (φ.symm z)) := by
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hp)] with z hz
    rw [φ.right_inv hz]
  refine ⟨(analyticAt_id.div hden hne).congr he, ?_⟩
  rw [← he.deriv_eq]
  have h2 := (hasDerivAt_id (φ p)).div hden.differentiableAt.hasDerivAt hne
  have h3 : deriv (fun z => z / (c + z * G (φ.symm z))) (φ p) = _ := h2.deriv
  rw [h3]
  simp only [id, hp0, zero_mul, add_zero, one_mul, sub_zero]
  exact div_ne_zero hc (pow_ne_zero 2 hc)

include hφ hp hp0 hc hfh hG hf

/-- **The map of a function with a simple pole is holomorphic.** -/
theorem p1ut_map_hol : P1soHol X (p1utMap X p f) := by
  have hCo := p1ut_isOpen_comp X p
  have key : ∀ y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1utMap X p f) y ∧
      P1soHoloAt X (p1utMap X p f) y := by
    intro y
    by_cases hy : y ∈ connectedComponent p
    · rcases eq_or_ne y p with rfl | hne
      · exact p1ut_smooth_of_chart (by norm_num)
          ⟨φ, hφ, hp, (p1ut_pole_read hφ hp hp0 hc hG).1⟩ (p1ut_map_pole hp hp0 hc hG hf)
      · refine p1ut_smooth_of_chart (s := 1) (by norm_num) (hfh y hy hne) ?_
        filter_upwards [hCo.mem_nhds hy, isOpen_ne.mem_nhds hne] with x h1 h2
        rw [p1utMap, if_pos ⟨h1, h2⟩]
    · refine p1ut_smooth_of_chart (s := -1) (by norm_num) (P1uaHolAt.const 0 y) ?_
      filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds hy] with x h1
      rw [p1utMap, if_neg fun h => h1 h.1, p1ut_neg_zero]
  exact ⟨fun y => (key y).1, fun y => (key y).2⟩

/-- Its differential at the pole is injective. -/
theorem p1ut_map_dinj : Injective (p1soDu X (p1utMap X p f) p) :=
  p1ut_inj_of_chart (by norm_num) (p1ut_map_hol hφ hp hp0 hc hfh hG hf) hφ hp
    (p1ut_map_pole hp hp0 hc hG hf) (p1ut_pole_read hφ hp hp0 hc hG).2

/-- It is not constant on the component of the pole. -/
theorem p1ut_map_NC : ∀ y ∈ connectedComponent p, P1soNC X (p1utMap X p f) y :=
  (p1so_component (p1ut_map_hol hφ hp hp0 hc hfh hG hf) p).resolve_left fun h =>
    p1so_not_inj_of_LC (by
      filter_upwards [(p1ut_isOpen_comp X p).mem_nhds mem_connectedComponent] with y hy
      exact h y hy) (p1ut_map_dinj hφ hp hp0 hc hfh hG hf)

/-- **It is injective on the component of the pole.** -/
theorem p1ut_map_inj : InjOn (p1utMap X p f) (connectedComponent p) :=
  p1ut_injOn (p1ut_map_hol hφ hp hp0 hc hfh hG hf) (p1ut_map_NC hφ hp hp0 hc hfh hG hf) (p := p)
    (fun _ hz h => p1ut_map_eq hz (h.trans p1ut_map_p)) (p1ut_map_dinj hφ hp hp0 hc hfh hG hf)

/-- **A component with a meromorphic function with one simple pole is a standard sphere.** -/
theorem p1ut_par_of_mero : ∃ g, P1soPar X p g := by
  obtain ⟨g, hg, -⟩ := p1so_par_of_injOn (p1ut_map_hol hφ hp hp0 hc hfh hG hf) p
    (p1ut_map_NC hφ hp hp0 hc hfh hG hf) (p1ut_map_inj hφ hp hp0 hc hfh hG hf)
  exact ⟨g, hg⟩

end Map

/-! ## 3. The uniformization theorem in genus zero -/

/-- **A component of genus zero with the two dipole potentials at a point is a standard
sphere.** -/
theorem p1ut_par_of_pot {p : X.S} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ)
    (hp : p ∈ φ.source) (hp0 : φ p = 0)
    (hg : NodalSurface.genusOf (connectedComponent p) ⟨p, mem_connectedComponent⟩ = 0)
    {u₁ u₂ : X.S → ℝ} (h₁ : P1uaPot X p φ 1 u₁) (h₂ : P1uaPot X p φ I u₂) :
    ∃ g, P1soPar X p g := by
  obtain ⟨f, c, G, hc, hfh, hG, hf⟩ := p1ut_mero hφ hp hp0 hg h₁ h₂
  exact p1ut_par_of_mero hφ hp hp0 hc hfh hG hf

/-- **The uniformization theorem in genus zero for one surface**, from the existence of the dipole
potentials on it. -/
theorem p1ut_unif_at (X : NodalSurface m)
    (hX : ∀ (p : X.S) (φ : OpenPartialHomeomorph X.S ℂ), P1soHolChart X φ → p ∈ φ.source →
      φ p = 0 → ∀ c : ℂ, ∃ u, P1uaPot X p φ c u) (x : X.S)
    (hg : NodalSurface.genusOf (connectedComponent x) ⟨x, mem_connectedComponent⟩ = 0) :
    ∃ g, P1soPar X x g := by
  obtain ⟨φ, hφ, hx, h0⟩ := p1so_exists_holChart X x
  obtain ⟨u₁, h₁⟩ := hX x φ hφ hx h0 1
  obtain ⟨u₂, h₂⟩ := hX x φ hφ hx h0 I
  exact p1ut_par_of_pot hφ hx h0 hg h₁ h₂

/-- **The uniformization theorem in genus zero** from the existence theorem for dipoles. -/
theorem p1ut_unif (h : P1uaMain) : P1soUnif := fun m X x hg => p1ut_unif_at X (h m X) x hg

/-! ## 4. The standard sphere -/

/-- The stereographic charts are holomorphic charts of the standard sphere. -/
theorem p1ut_std_chart (s : ℝ) (hs : s ^ 2 = 1) :
    P1soHolChart sphere3 (holChart s hs : OpenPartialHomeomorph S2 ℂ) where
  smooth := fun (_ : S2) hy => contMDiffAt_holChart s hs hy
  smooth_symm := fun _ _ => (contMDiff_holChart_symm s hs).contMDiffAt
  holo := fun (_ : S2) hy v => (holChart_holo s hs _ hy).2 v

/-- **On the standard sphere** the potential with the singularity `Re(c/σ₋₁)` at `e₂` is
`Re(c σ₁)`. -/
theorem p1ut_std_pot (c : ℂ) : P1uaPot sphere3 (pt 2)
    (holChart (-1) (by norm_num) : OpenPartialHomeomorph S2 ℂ) c
      fun y : S2 => (c * sig y).re where
  harm := fun (y : S2) _ hne => ⟨fun y : S2 => c * sig y,
    (P1uaHolAt.const c _).mul (p1ua_hol_chart (p1ut_std_chart 1 (by norm_num))
      (p1cls_mem_source_one hne)), Eventually.of_forall fun _ => rfl⟩
  pole := ⟨fun _ => 0, P1uaHolAt.const 0 _, by
    set φ : OpenPartialHomeomorph S2 ℂ := holChart (-1) (by norm_num) with hφ
    have h1 : ∀ᶠ y : S2 in 𝓝[≠] (pt 2), y ∈ φ.source :=
      mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds pt2_mem_holChart_neg_source)
    have h2 : ∀ᶠ y : S2 in 𝓝[≠] (pt 2), y ≠ pt 2 := self_mem_nhdsWithin
    have h3 : ∀ᶠ y : S2 in 𝓝[≠] (pt 2), (c * sig y).re = (c / φ y + 0).re := by
      filter_upwards [h1, h2] with y hy hne
      have h4 : φ y ≠ 0 := fun h => hne (φ.injOn hy pt2_mem_holChart_neg_source
        (h.trans holChart_neg_pt2.symm))
      have h5 : y = sig.symm (φ y)⁻¹ := by rw [← tau_neg_eq h4]; exact (φ.left_inv hy).symm
      have h6 : sig y = (φ y)⁻¹ := by
        conv_lhs => rw [h5]
        exact holChart_holChart_symm 1 _ _
      rw [h6, add_zero, div_eq_mul_inv]
    exact h3⟩

/-- **The hypotheses of `p1ut_par_of_pot` hold together on the standard sphere.** -/
theorem p1ut_std_hyps :
    P1soHolChart sphere3 (holChart (-1) (by norm_num) : OpenPartialHomeomorph S2 ℂ) ∧
    pt 2 ∈ (holChart (-1) (by norm_num)).source ∧ holChart (-1) (by norm_num) (pt 2) = 0 ∧
    NodalSurface.genusOf (connectedComponent (pt 2)) ⟨pt 2, mem_connectedComponent⟩ = 0 ∧
    ∀ c : ℂ, ∃ u, P1uaPot sphere3 (pt 2)
      (holChart (-1) (by norm_num) : OpenPartialHomeomorph S2 ℂ) c u := by
  refine ⟨p1ut_std_chart _ _, pt2_mem_holChart_neg_source, holChart_neg_pt2, ?_,
    fun c => ⟨_, p1ut_std_pot c⟩⟩
  have h1 : SimplyConnectedSpace S2 := p1so_simplyConnected
  have h2 : connectedComponent (pt 2) = (univ : Set S2) :=
    PreconnectedSpace.connectedComponent_eq_univ _
  have h3 : SimplyConnectedSpace (connectedComponent (pt 2)) :=
    ((Homeomorph.setCongr h2).trans (Homeomorph.Set.univ S2)).toHomotopyEquiv.simplyConnectedSpace
  exact p1so_genus_sc _

end GWMemoir
