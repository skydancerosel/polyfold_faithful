import GWMemoir.P1Kj3
import GWMemoir.P1Kj5

/-!
# The memoir's chart at a nodal centre in the coordinates of a twisted chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, one node.

* `p1kj_basemap`: a smooth map `w` of a component with `φ(w) = ψ(u)` near the nodal points and with
  values in the range of `ex_b`;
* `P1kjCen L u Θ ψ`: a smooth centre `u` on the two spheres with a smooth frame `Θ` of `u*TS²`;
* `p1kjM L u Θ η`: the map `exp_u(Θη)`;
* **`p1kj_two_base`**: the base point `b ∈ E_{u₀}`, smooth and small, such that both components
  satisfy `P1kjCmp` with one constant `κ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The base map on a component -/

lemma p1kj_e2_sm : ContMDiff 𝐈 𝐈 ∞ (φ₂).symm := contMDiff_s2_symm _

lemma p1kj_e2_zero : (φ₂).symm (0 : E2) = pt 2 := by
  rw [← p1kj_chart_e2]; exact (φ₂).left_inv (mem_extChartAt_source _)

/-- The map `φ⁻¹(ψ(u))` near a nodal point. -/
def p1kjq (u : S2 → S2) (ψ : OpenPartialHomeomorph S2 E2) (y : S2) : S2 := (φ₂).symm (ψ (u y))

lemma p1kj_q_nbhd {b u : S2 → S2} (hb : ContMDiff 𝐈 𝐈 ∞ b) (hu : ContMDiff 𝐈 𝐈 ∞ u) {p : S2}
    (hbp : b p = pt 2) {ψ : OpenPartialHomeomorph S2 E2}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2) (hs : u p ∈ ψ.source ∧ ψ (u p) = 0) :
    ∃ U : Set S2, IsOpen U ∧ p ∈ U ∧ (∀ y ∈ U, p1kjq u ψ y ∈ p1NLocImg (b y)) ∧
      ∀ y ∈ U, ContMDiffAt 𝐈 𝓘(ℝ, E3) ∞
        (fun y => p1hk1V ((b y : E3), (p1kjq u ψ y : E3))) y := by
  set U₀ : Set S2 := u ⁻¹' ψ.source with hU₀
  have hU₀o : IsOpen U₀ := ψ.open_source.preimage hu.continuous
  have hqs : ∀ y ∈ U₀, ContMDiffAt 𝐈 𝐈 ∞ (p1kjq u ψ) y := fun y hy =>
    (p1kj_e2_sm (ψ (u y))).comp y (((contMDiffOn_of_mem_maximalAtlas hψ).contMDiffAt
      (ψ.open_source.mem_nhds hy)).comp y (hu y))
  have hUi : IsOpen (U₀ ∩ (fun y => (b y, p1kjq u ψ y)) ⁻¹'
      {p : S2 × S2 | p.2 ∈ p1NLocImg p.1}) := by
    have h1 : ContinuousOn (fun y => (b y, p1kjq u ψ y)) U₀ := fun y hy =>
      (hb.continuous.continuousAt.prodMk (hqs y hy).continuousAt).continuousWithinAt
    exact h1.isOpen_inter_preimage hU₀o p1hi_isOpen_dom
  refine ⟨_, hUi, ⟨hs.1, ?_⟩, fun y hy => hy.2, fun y hy => ?_⟩
  · change p1kjq u ψ p ∈ p1NLocImg (b p)
    rw [p1kjq, hs.2, hbp, p1kj_e2_zero]; exact p1kj_self_img _
  · have h1 : ContMDiffAt 𝐈 𝓘(ℝ, E3) ∞ (fun y => (b y : E3)) y :=
      ((contMDiff_coe_sphere (m := ∞) (n := 2)).comp hb) y
    have h2 : ContMDiffAt 𝐈 𝓘(ℝ, E3) ∞ (fun y => (p1kjq u ψ y : E3)) y :=
      ((contMDiff_coe_sphere (m := ∞) (n := 2)) (p1kjq u ψ y)).comp y (hqs y hy.1)
    have h3 : p1kjq u ψ y ∈ p1NLocImg (b y) := hy.2
    exact ContMDiffAt.comp (g := p1hk1V) (f := fun y : S2 => ((b y : E3), (p1kjq u ψ y : E3))) y
      (p1hk1V_smooth h3).contMDiffAt (h1.prodMk_space h2)

/-- **Glueing of germs of smooth functions** at finitely many points of `S²`. -/
lemma p1kj_germs (P : Finset S2) {f : S2 → S2 → E3}
    (hf : ∀ p ∈ P, ∀ᶠ y in 𝓝 p, ContMDiffAt 𝐈 𝓘(ℝ, E3) ∞ (f p) y) :
    ∃ W : S2 → E3, ContMDiff 𝐈 𝓘(ℝ, E3) ∞ W ∧ ∀ p ∈ P, ∀ᶠ y in 𝓝 p, W y = f p y := by
  classical
  have hχ : ∀ p ∈ P, ∃ χ : S2 → ℝ, ContMDiff 𝐈 𝓘(ℝ) ∞ χ ∧ (∀ᶠ y in 𝓝 p, χ y = 1) ∧
      (∀ y ∈ tsupport χ, ContMDiffAt 𝐈 𝓘(ℝ, E3) ∞ (f p) y) ∧
      ∀ p' ∈ P, p' ≠ p → p' ∉ tsupport χ := fun p hp => by
    have h1 : (↑(P.erase p) : Set S2)ᶜ ∈ 𝓝 p :=
      (P.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨g, -, hg⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝐈) p).mem_iff.1
      (inter_mem (hf p hp) h1)
    exact ⟨g, g.contMDiff, g.eventuallyEq_one, fun y hy => (hg hy).1,
      fun p' hp' hne h => (hg h).2 (by simpa using ⟨hp', hne⟩)⟩
  choose! χ hχs hχ1 hχt hχn using hχ
  refine ⟨fun y => ∑ p ∈ P, χ p y • f p y, ?_, fun p hp => ?_⟩
  · refine contMDiff_finsetSum fun p hp => contMDiff_of_tsupport fun y hy => ?_
    exact (hχs p hp y).smul (hχt p hp y (tsupport_smul_subset_left _ _ hy))
  · have h1 : ∀ p' ∈ P.erase p, ∀ᶠ y in 𝓝 p, χ p' y = 0 := fun p' hp' => by
      obtain ⟨hne, hp''⟩ := Finset.mem_erase.1 hp'
      exact notMem_tsupport_iff_eventuallyEq.1 (hχn p' hp'' p hp (Ne.symm hne))
    filter_upwards [hχ1 p hp, (Filter.eventually_all_finset _).2 h1] with y e1 e2
    rw [← Finset.add_sum_erase _ _ hp, e1, one_smul, Finset.sum_eq_zero, add_zero]
    intro p' hp'
    rw [e2 p' hp', zero_smul]

/-- **A smooth map with `φ(w) = ψ(u)` near the nodal points.** -/
theorem p1kj_basemap {b u : S2 → S2} (hb : ContMDiff 𝐈 𝐈 ∞ b) (hu : ContMDiff 𝐈 𝐈 ∞ u)
    {P : Finset S2} (hbP : ∀ p ∈ P, b p = pt 2) {ψ : S2 → OpenPartialHomeomorph S2 E2}
    (hψ : ∀ p ∈ P, ψ p ∈ IsManifold.maximalAtlas 𝐈 ∞ S2)
    (hs : ∀ p ∈ P, u p ∈ (ψ p).source ∧ ψ p (u p) = 0) :
    ∃ w : S2 → S2, ContMDiff 𝐈 𝐈 ∞ w ∧ (∀ y, w y ∈ p1NLocImg (b y)) ∧
      ∀ p ∈ P, w p = pt 2 ∧ ∀ᶠ y in 𝓝 p, φ₂ (w y) = ψ p (u y) := by
  have hU := fun p hp => p1kj_q_nbhd hb hu (hbP p hp) (hψ p hp) (hs p hp)
  obtain ⟨W, hWs, hWn⟩ := p1kj_germs P
    (f := fun p y => p1hk1V ((b y : E3), (p1kjq u (ψ p) y : E3))) fun p hp => by
      obtain ⟨U, hUo, hpU, -, hUs⟩ := hU p hp
      exact mem_of_superset (hUo.mem_nhds hpU) hUs
  have hwn : ∀ p ∈ P, ∀ᶠ y in 𝓝 p, p1NLocEx ⟨b y, retrD (b y) (W y)⟩ = p1kjq u (ψ p) y :=
    fun p hp => by
      obtain ⟨U, hUo, hpU, hUi, -⟩ := hU p hp
      filter_upwards [hWn p hp, hUo.mem_nhds hpU] with y e hy
      rw [e]
      exact p1NLoc_ex_inv (hUi y hy)
  refine ⟨fun y => p1NLocEx ⟨b y, retrD (b y) (W y)⟩,
    fun y => (contMDiff_p1NLocEx _).comp y (p1kj_tot (hb y) (hWs y)),
    fun y => p1NLocEx_mem_img _ _, fun p hp => ⟨?_, ?_⟩⟩
  · refine (hwn p hp).self_of_nhds.trans ?_
    rw [p1kjq, (hs p hp).2, p1kj_e2_zero]
  · filter_upwards [hwn p hp] with y e
    rw [e]; exact (φ₂).right_inv (by rw [S2_target]; trivial)

/-! ## 2. The centre of the memoir on the two spheres -/

/-- **A centre in the memoir's sense on the two spheres**: `u` is smooth on both components, `Θ` is
a smooth frame of `u*TS²` along the centre `u₀` of our charts, and `ψ` is a chart at the nodal value
in which `exp` is affine and the frame is the identity near the nodal points. -/
structure P1kjCen (L : LocalAddition E2 S2) (u : twoSpheres.S → S2)
    (Θ : twoSpheres.S → E2 →L[ℝ] E2) (ψ : OpenPartialHomeomorph S2 E2) : Prop where
  u_main : ContMDiff 𝐈 𝐈 ∞ fun y => u (Sum.inl y)
  u_ghost : ContMDiff 𝐈 𝐈 ∞ fun y => u (Sum.inr y)
  node : u (Sum.inl (pt 2)) = u (Sum.inr (pt 2))
  frame_main : ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun y =>
    p1wiHat y (u (Sum.inl y)) (Θ (Sum.inl y))
  frame_ghost : ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun y =>
    p1wiHat (pt 2) (u (Sum.inr y)) (Θ (Sum.inr y))
  frame_inj : ∀ z, Injective (Θ z)
  atlas : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2
  chart : u (Sum.inl (pt 2)) ∈ ψ.source ∧ ψ (u (Sum.inl (pt 2))) = 0
  affine : P1kjAff L ψ
  near_main : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ v : E2,
    (mfderiv 𝐈 𝐈 ψ (u (Sum.inl y)) (Θ (Sum.inl y) v) : E2) =
      tangentCoordChange 𝐈 y (pt 2 : S2) y v
  near_ghost : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ v : E2,
    (mfderiv 𝐈 𝐈 ψ (u (Sum.inr y)) (Θ (Sum.inr y) v) : E2) =
      tangentCoordChange 𝐈 (pt 2 : S2) (pt 2 : S2) (pt 2) v

/-- **The memoir's map `exp_u(Θη)`.** -/
def p1kjM (L : LocalAddition E2 S2) (u : twoSpheres.S → S2) (Θ : twoSpheres.S → E2 →L[ℝ] E2)
    (η : Section E2 twoSpheres) (z : twoSpheres.S) : S2 := L.ex ⟨u z, Θ z (η z)⟩

section Two

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hδ : ∀ m, δ m < 2 * Real.pi)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "𝐖" => p1kjW hA δ h0 hmono hD

/-- A point of `E_{u₀}` with a smooth representative on all levels is smooth. -/
lemma p1kj_mem_smooth {x : EU 0}
    (h : ∀ n, ∃ w : (blocks A δ h0 hmono) n, (blocks A δ h0 hmono).toBase n w = x.1) :
    x ∈ (EU).smooth := by
  refine (EU).mem_smooth_iff.2 fun n => ?_
  obtain ⟨w, hw⟩ := h n
  have hm : (blocks A δ h0 hmono).toBase n w ∈ p1NEu hA δ h0 hmono := by rw [hw]; exact x.2
  exact ⟨⟨w, hm⟩, Subtype.ext ((ScBanach.ofSubspace_toBase_coe _ n _).trans hw)⟩

include hG hδ in
/-- **A point of `E_{u₀}` whose map is smooth is a smooth point.** -/
theorem p1kj_smooth_pt {x : EU 0} (hx : ContMDiff 𝐈 𝐈 ∞ (𝐖 x)) :
    x ∈ (EU).smooth ∧ Continuous fun y => incD (p1NFold y) (ηA x y) := by
  have hs : P1kjSm p1NFold (p1hiSec p1NFold (𝐖 x)) :=
    p1kj_sec_smooth contMDiff_p1NFold hx fun y => p1NLocEx_mem_img _ _
  have he : p1hiSec p1NFold (𝐖 x) = ηA x := funext fun y => p1NLocInv_ex _ _
  rw [he] at hs
  obtain ⟨v, hv, hl⟩ := p1kj_smooth_rep (p1hi_at_two hA hG) (p1hi_cap_two (hA := hA) hG)
    contMDiff_p1NFold hs h0 hmono hδ
  have hr := (p1NEta_spec hA δ h0 hmono hD x).2.2.1
  have hvx : v = x.1 := Prod.ext
    (funext fun ik => H_ext_ae ((hv.1 ik.1 ik.2).trans (hr.1 ik.1 ik.2).symm))
    (funext fun jk => Prod.ext ((hv.2 jk.1 jk.2).1.trans (hr.2 jk.1 jk.2).1.symm)
      (H_ext_ae (((hv.2 jk.1 jk.2).2).trans ((hr.2 jk.1 jk.2).2).symm)))
  exact ⟨p1kj_mem_smooth hA δ h0 hmono hD (hvx ▸ hl),
    (contMDiff_p1l_incD.comp hs).continuous⟩

include hG hδ in
/-- **The base point**: `b ∈ E_{u₀}` smooth and small, such that both components satisfy the
relations of `P1kjCmp` with the same constant. -/
theorem p1kj_two_base {L : LocalAddition E2 S2} {u : twoSpheres.S → S2}
    {Θ : twoSpheres.S → E2 →L[ℝ] E2} {ψ : OpenPartialHomeomorph S2 E2} (hC : P1kjCen L u Θ ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : EU 0) (κ : E2), b ∈ (EU).smooth ∧ ‖b‖ < ε ∧
      (Continuous fun y => incD (p1NFold y) (ηA b y)) ∧
      P1kjCmp L id (fun y => u (Sum.inl y)) (fun y => Θ (Sum.inl y)) (fun y => ηA b (Sum.inl y))
        {pt 2} (fun _ => ψ) (fun _ => κ) ∧
      P1kjCmp L (fun _ => pt 2) (fun y => u (Sum.inr y)) (fun y => Θ (Sum.inr y))
        (fun y => ηA b (Sum.inr y)) {pt 2} (fun _ => ψ) (fun _ => κ) := by
  obtain ⟨w₁, hw₁, hi₁, hn₁⟩ := p1kj_basemap (b := id) contMDiff_id hC.u_main (P := {pt 2})
    (fun p hp => Finset.mem_singleton.1 hp) (ψ := fun _ => ψ) (fun _ _ => hC.atlas)
    (fun p hp => by rw [Finset.mem_singleton.1 hp]; exact hC.chart)
  obtain ⟨w₂, hw₂, hi₂, hn₂⟩ := p1kj_basemap (b := fun _ => pt 2) contMDiff_const hC.u_ghost
    (P := {pt 2}) (fun p hp => rfl) (ψ := fun _ => ψ) (fun _ _ => hC.atlas)
    (fun p hp => by rw [Finset.mem_singleton.1 hp, ← hC.node]; exact hC.chart)
  obtain ⟨hm₁, hn₁⟩ := hn₁ _ (Finset.mem_singleton_self _)
  obtain ⟨hm₂, hn₂⟩ := hn₂ _ (Finset.mem_singleton_self _)
  have hnod : ∀ x y, s(x, y) ∈ twoSpheres.nodes →
      (Sum.elim w₁ w₂ : twoSpheres.S → S2) x = (Sum.elim w₁ w₂ : twoSpheres.S → S2) y := by
    intro x y hxy
    rcases Sym2.eq_iff.1 (mem_singleton_iff.1 hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hm₁.trans hm₂.symm
    · exact hm₂.trans hm₁.symm
  have hK : ∀ j, (p1NAtlas A hA).node j ∉ ({Sum.inl (pt 1)} : Set twoSpheres.S) := fun j h => by
    rcases twoSpheres_nodal_cases (p1n_node_nodal (A := A) j) with h' | h'
    · exact p1hd_pt_ne (by decide) (Sum.inl_injective (h.symm.trans h'))
    · exact Sum.inl_ne_inr (h.symm.trans h')
  obtain ⟨e, v, he, hem, hev, hl, hvε, he0, hκ⟩ := p1kj_base (p1hi_at_two hA hG)
    (p1hi_cap_two (hA := hA) hG) contMDiff_p1NFold h0 hmono hδ
    (fun p hp z hz => by
      rw [mem_singleton_iff.1 hp] at hz
      rcases Sym2.mem_iff.1 hz with rfl | rfl <;> rfl)
    (w := Sum.elim w₁ w₂) (hw₁.sumElim hw₂) (fun y => by
      rcases y with y | y
      · exact hi₁ y
      · exact hi₂ y) hnod isCompact_singleton hK hε
  obtain ⟨κ, hκ⟩ := hκ _ (mem_singleton _)
  have hec : IsContSection p1NFold e := p1kj_sm_cont he
  set b : EU 0 := ⟨v, (mem_p1NEu_iff hA δ h0 hmono).2 ⟨e, hec, hem, hev, he0 _ rfl⟩⟩ with hb
  have hηb : ηA b = e := p1NEta_eq hA δ h0 hmono hD hec hev
  have hsE : ContMDiff 𝐈 𝓘(ℝ, E3) ∞ fun y => incD (p1NFold y) (e y) := contMDiff_p1l_incD.comp he
  have k1 := hκ (Sum.inl (pt 2)) (Sym2.mem_mk_left _ _)
  have k2 := hκ (Sum.inr (pt 2)) (Sym2.mem_mk_right _ _)
  have k1' := (continuous_inl (X := S2) (Y := S2)).continuousAt.eventually k1
  have k2' := (continuous_inr (X := S2) (Y := S2)).continuousAt.eventually k2
  refine ⟨b, κ, p1kj_mem_smooth hA δ h0 hmono hD hl, hvε, by rw [hηb]; exact hsE.continuous,
    ?_, ?_⟩
  · rw [hηb]
    exact
      { b_smooth := contMDiff_id
        u_smooth := hC.u_main
        frame_smooth := hC.frame_main
        frame_inj := fun y => hC.frame_inj _
        sec_smooth := hsE.comp ContMDiff.inl
        node := fun p hp => Finset.mem_singleton.1 hp
        chart := fun p hp => by rw [Finset.mem_singleton.1 hp]; exact hC.chart
        affine := fun _ _ => hC.affine
        near := fun p hp => by
          rw [Finset.mem_singleton.1 hp]
          filter_upwards [hC.near_main, hn₁, k1'] with y a1 a2 a3
          exact ⟨a1, by rw [← a2]; exact a3⟩ }
  · rw [hηb]
    exact
      { b_smooth := contMDiff_const
        u_smooth := hC.u_ghost
        frame_smooth := hC.frame_ghost
        frame_inj := fun y => hC.frame_inj _
        sec_smooth := hsE.comp ContMDiff.inr
        node := fun p hp => rfl
        chart := fun p hp => by rw [Finset.mem_singleton.1 hp, ← hC.node]; exact hC.chart
        affine := fun _ _ => hC.affine
        near := fun p hp => by
          rw [Finset.mem_singleton.1 hp]
          filter_upwards [hC.near_ghost, hn₂, k2'] with y a1 a2 a3
          exact ⟨a1, by rw [← a2]; exact a3⟩ }

end Two

end GWMemoir
