import GWMemoir.P1Kj10
import GWMemoir.P1Hu4

/-!
# The memoir's charts at smooth centres with the marked points on the ghost sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 3.6 and 3.9.  The
domain has one node and the three marked points on the ghost sphere, with the modulus `κ`.

* `p1kjTm F`: the map `(λ, a, η) ↦ (λ, F(a, η))` on the sc-Banach space of the chart, sc-smooth if
  `F` is sc-smooth and preserves the sections vanishing at `e₀`;
* **`p1kj_trip_emb`**: the memoir's chart at `u` is an open sc-embedding into the twisted chart, over
  the modulus and the gluing parameter;
* `P1kjChartT`, **`p1kjT_exists`**, **`p1kjT_sub`**: the memoir's chart
  `(λ, a, η) ↦ ⊕_a exp_u(Θη)` as a uniformizer of the category of all stable maps of the class, its
  existence for every normalized smooth `u` and all small radii, and its compatibility with the
  family `p1hiFam`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff stdCutoff isCutoff_stdCutoff)

/-! ## 1. The ambient maps -/

section Amb

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C)

local notation "EU2" => p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
local notation "ηC" => p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
set_option quotPrecheck false in
local notation "EN" => (ScBanach.const ℂ).prod EU2
set_option quotPrecheck false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)

/-- **The map `(λ, a, η) ↦ (λ, F(a, η))`.** -/
def p1kjTm (F : EN 0 → EN 0) (z : ET 0) : ET 0 :=
  ((z.1.1, fun _ => (F (p1ttJ C hle z)).1), scCod (nt_isScSubspace_Eu C) (p1ttFv C hle F) z)

variable {C hle}

/-- **It is sc-smooth.** -/
theorem p1kjTm_smooth {F : EN 0 → EN 0} {V : Set (EN 0)} (hV : IsOpen V)
    (hF : IsScSmooth (E := EN) (F := EN) V F)
    (hE : ∀ z ∈ p1ttJ C hle ⁻¹' V, p1ttFv C hle F z ∈ ntEu C) :
    IsOpen (p1ttJ C hle ⁻¹' V) ∧
      IsScSmooth (E := ET) (F := ET) (p1ttJ C hle ⁻¹' V) (p1kjTm C hle F) := by
  have hJ := isScSmooth_p1ttJ C hle
  have hUo : IsOpen (p1ttJ C hle ⁻¹' V) :=
    hV.preimage (continuousOn_univ.1 (hJ 0).continuousOn_base)
  have hUd : IsScDomain ET (p1ttJ C hle ⁻¹' V) := p1nsi_isScDomain hUo
  have hVd : IsScDomain EN V := p1nsi_isScDomain hV
  have hFJ := hF.comp hUd hVd (hJ.of_subset hUd (subset_univ _)) fun z hz => hz
  refine ⟨hUo, ?_⟩
  have h1 : IsScSmooth (E := ET) (F := ScBanach.const ℂ) (p1ttJ C hle ⁻¹' V)
      fun z => (F (p1ttJ C hle z)).1 :=
    IsScSmooth.comp hUd (isScDomain_univ _)
      ((ScBanach.prodFstOp (ScBanach.const ℂ) EU2).isScSmooth (isScDomain_univ _)) hFJ
      (mapsTo_univ _ _)
  have h2 : IsScSmooth (E := ET) (F := blocks C.A C.δ C.h0 C.hmono) (p1ttJ C hle ⁻¹' V)
      fun z => (F (p1ttJ C hle z)).2.1 := by
    have e1 := IsScSmooth.comp hUd (isScDomain_univ _)
      ((ScBanach.prodSndOp (ScBanach.const ℂ) EU2).isScSmooth (isScDomain_univ _)) hFJ
      (mapsTo_univ _ _)
    exact IsScSmooth.comp hUd (isScDomain_univ _) ((p1ncbIncl (p1n_isScSubspace_Eu
      (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C))).isScSmooth (isScDomain_univ _)) e1
      (mapsTo_univ _ _)
  have h3 : IsScSmooth (E := ET) (F := ScBanach.const (ℂ × (Fin sphTree2.k → ℂ)))
      (p1ttJ C hle ⁻¹' V) fun z => z.1 :=
    (ScBanach.prodFstOp (ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) (ntEuSc C)).isScSmooth hUd
  have h4 := h1.scPair hUd h3
  have h5' : IsScSmooth
      (E := (ScBanach.const ℂ).prod (ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))))
      (F := ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) univ
      (fun q : ℂ × (ℂ × (Fin sphTree2.k → ℂ)) => ((q.2.1, fun _ => q.1) :
        ℂ × (Fin sphTree2.k → ℂ))) :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _)
      ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_pi.2 fun _ => contDiff_fst)).contDiffOn
  exact (h5'.comp hUd (isScDomain_univ _) h4 (mapsTo_univ _ _)).scPair hUd
    (isScSmooth_scCod (nt_isScSubspace_Eu C) hUo h2 hE)

lemma p1kjTm_par {F : EN 0 → EN 0} {z : ET 0} :
    (p1kjTm C hle F z).1 = (z.1.1, fun _ => (F (p1ttJ C hle z)).1) := rfl

lemma p1kjTm_snd {F : EN 0 → EN 0} {z : ET 0} :
    (p1kjTm C hle F z).2 = scCod (nt_isScSubspace_Eu C) (p1ttFv C hle F) z := rfl

lemma p1kjTm_J {F : EN 0 → EN 0} {z : ET 0} (hE : p1ttFv C hle F z ∈ ntEu C) :
    p1ttJ C hle (p1kjTm C hle F z) = F (p1ttJ C hle z) :=
  Prod.ext (by rw [p1ttJ_fst, p1kjTm_par])
    (Subtype.ext ((p1ttJ_snd_val _).trans (by rw [p1kjTm_snd]; exact p1ttFv_cod hE)))

/-- A point is determined by the modulus and the point `(a, η)`. -/
lemma p1kjT_ext {z z' : ET 0} (h : z.1.1 = z'.1.1) (h' : p1ttJ C hle z = p1ttJ C hle z') :
    z = z' := by
  refine Prod.ext (Prod.ext h (funext fun j => ?_)) (Subtype.ext ?_)
  · rw [p1nb_fin_eq j]
    exact congrArg Prod.fst h'
  · have k := congrArg (fun q : EN 0 => q.2.1) h'
    exact (p1ttJ_snd_val (hle := hle) z).symm.trans (k.trans (p1ttJ_snd_val z'))

/-- The sections of the tree chart are the sections of `twoSpheres` vanishing at `e₀`. -/
lemma p1kj_mem_ntEu (hEc : P1TripEc C) {x : EU2 0} (h : ηC x (Sum.inl (pt 0)) = 0) :
    x.1 ∈ ntEu C := by
  obtain ⟨k1, -, k2, -⟩ := p1NEta_spec (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) x
  exact hEc _ x.2 ⟨_, k1, k2, h⟩

end Amb

/-! ## 2. The embedding -/

section Emb

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} (hE : P1TripObjE0 C) (hEc : P1TripEc C)
  (h1 : ∀ j, (ntA2 C).s0 j = 1) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU2" => p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
local notation "ηC" => p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
local notation "𝐖" => p1kjW (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
local notation "𝐎" => p1hfO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
  (p1nb_sigDisc C) C.hδ0 hβ
set_option quotPrecheck false in
local notation "EN" => (ScBanach.const ℂ).prod EU2
set_option quotPrecheck false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)

/-- The data of a chart with smaller radii. -/
abbrev P1hgDat.cut (D : P1hgDat) {t r s : ℝ} (ht : 0 < t) (hr : 0 < r) (hs : 0 < s) : P1hgDat :=
  { D with t := t, tpos := ht, r := r, pos := hr, s := s, spos := hs }

/-- The data of a chart with one node, without the modulus. -/
abbrev P1hgDat.nod (D : P1hgDat) : P1hfDat := ⟨D.A, 0, D.r, D.pos, D.s, D.spos, D.s₁⟩

lemma p1kjT_par_eq (z : ET 0) : z.1.2 = fun _ => (p1ttJ C hle z).1 := funext fun j => by
  rw [p1nb_fin_eq j, p1ttJ_fst]

lemma p1kjT_norm (z : ET 0) : ‖z.1.2‖ = ‖(p1ttJ C hle z).1‖ := by
  have : Nonempty (Fin sphTree2.k) := ⟨p1nbJ⟩
  rw [p1kjT_par_eq (hle := hle) z, pi_norm_const]

lemma p1kjT_mem_iff {D : P1hgDat} {z : ET 0} : z ∈ p1hgO C hβ D ↔
    (D.κ₀ + z.1.1 ∈ ball D.κ₀ D.t ∧ (z.1.2, z.2) ∈ ntO C hβ D.r ∧
      ‖z.1.2‖ < saA1 (p1nb_glueCharts C)) ∧ ‖z.1.2‖ < D.s := by
  rw [p1hgO, p1t1O, mem_inter_iff, p1tuO_mem_iff C hβ, mem_ofPred_eq]

lemma p1kjT_mem_nod {D : P1hgDat} {y : EN 0} : y ∈ 𝐎 D.nod ↔
    y ∈ p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
      (p1nb_sigDisc C) C.hδ0 hβ D.r ∧ ‖y.1‖ < D.s := Iff.rfl

lemma p1kjT_pair {r : ℝ} {p q : Fin sphTree2.k → ℂ} {x : (blocks C.A C.δ C.h0 C.hmono) 0}
    (hx : x ∈ ntEu C) {w : (ntEuSc C) 0} (h : p = q) (h' : x = w.1)
    (hm : ((p, (⟨x, hx⟩ : (ntEuSc C) 0)) :
      ((ScBanach.const (Fin sphTree2.k → ℂ)).prod (ntEuSc C)) 0) ∈ ntO C hβ r) :
    ((q, w) : ((ScBanach.const (Fin sphTree2.k → ℂ)).prod (ntEuSc C)) 0) ∈ ntO C hβ r := by
  obtain rfl := h
  obtain rfl := h'
  exact hm

lemma p1kjT_to {r : ℝ} {z : ET 0} (b : (z.1.2, z.2) ∈ ntO C hβ r)
    (c : ‖z.1.2‖ < saA1 (p1nb_glueCharts C)) :
    p1ttJ C hle z ∈ p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
      (p1nb_sigDisc C) C.hδ0 hβ r :=
  p1nb_mem_p1NO C hβ hle b c

lemma p1kjT_of_aux {r : ℝ} {y : EN 0} (b : y ∈ p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono
    (p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C) C.hδ0 hβ r)
    (c : ‖y.1‖ < ntSpA1 C) {w : (ntEuSc C) 0} (h : y.2.1 = w.1) {q : Fin sphTree2.k → ℂ}
    (h' : (fun _ => y.1) = q) :
    ((q, w) : ((ScBanach.const (Fin sphTree2.k → ℂ)).prod (ntEuSc C)) 0) ∈ ntO C hβ r := by
  have hE' : y.2.1 ∈ ntEu C := h ▸ w.2
  exact p1kjT_pair hβ hE' h' h (p1nb_mem_ntO C hβ b c hE')

lemma p1kjT_of {r : ℝ} {z : ET 0} (b : p1ttJ C hle z ∈ p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono
    (p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C) C.hδ0 hβ r)
    (c : ‖(p1ttJ C hle z).1‖ < ntSpA1 C) :
    ((z.1.2, z.2) : ((ScBanach.const (Fin sphTree2.k → ℂ)).prod (ntEuSc C)) 0) ∈ ntO C hβ r :=
  p1kjT_of_aux hβ b c (p1ttJ_snd_val (hle := hle) z) (p1kjT_par_eq (hle := hle) z).symm

lemma p1kjT_lt {r : ℝ} {z : ET 0} (b : (z.1.2, z.2) ∈ ntO C hβ r) :
    ‖(p1ttJ C hle z).1‖ < ntSpA1 C := by
  have d := ((ntO_mem_iff C hβ).1 b).1
  rw [← p1kjT_norm]
  exact d

lemma p1kjT_lt' {r : ℝ} {y : EN 0} (b : y ∈ p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono
    (p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C) C.hδ0 hβ r) :
    ‖y.1‖ < saA1 (p1nb_glueCharts C) := ((mem_p1NO _ _ _ _ _ _ _ _ hβ).1 b).1

variable (hle) in
/-- **Membership**: `κ₀ + λ` lies in the disc of the moduli and `(a, η)` in the splicing core of
`twoSpheres`. -/
lemma mem_p1kjT {D : P1hgDat} {z : ET 0} : z ∈ p1hgO C hβ D ↔
    D.κ₀ + z.1.1 ∈ ball D.κ₀ D.t ∧ p1ttJ C hle z ∈ 𝐎 D.nod ∧ ‖(p1ttJ C hle z).1‖ < ntSpA1 C := by
  have hn := p1kjT_norm (hle := hle) z
  refine (p1kjT_mem_iff hβ).trans ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨⟨a, b, c⟩, h'⟩ := h
    exact ⟨a, (p1kjT_mem_nod hβ).2 ⟨p1kjT_to hβ b c, hn.symm.trans_lt h'⟩, p1kjT_lt hβ b⟩
  · obtain ⟨a, b, c⟩ := h
    obtain ⟨b, b'⟩ := (p1kjT_mem_nod hβ).1 b
    exact ⟨⟨a, p1kjT_of hβ b c, hn.trans_lt (p1kjT_lt' hβ b)⟩, hn.trans_lt b'⟩

set_option maxHeartbeats 1000000 in
-- the maps of `p1kj_two_amb` are restricted to the sections vanishing at `e₀`
include hE hEc h1 hW in
/-- **The memoir's chart is an open sc-embedding into the twisted chart**, with the three marked
points on the ghost sphere, over the modulus and the gluing parameter. -/
theorem p1kj_trip_emb {L : LocalAddition E2 S2} {u : twoSpheres.S → S2}
    {Θ : twoSpheres.S → E2 →L[ℝ] E2} {ψ : OpenPartialHomeomorph S2 E2} (hC : P1kjCen L u Θ ψ)
    {D : P1hgDat} (hN : P1hkNeck (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D.r)
    {y₀ : (ntEuSc C) 0} (hyr : ‖y₀‖ < D.r)
    (hu : ∀ z, p1Mob (D.A.c z) (𝐖 (p1nbIncl C hle y₀) z) = u z) :
    ∃ ε > 0, ∀ (t r s : ℝ) (ht : 0 < t) (hr : 0 < r) (hs : 0 < s), t ≤ D.t → r ≤ ε → s ≤ ε →
      ∃ (τ : p1hgOU C hβ (D.cut ht hr hs) → p1hgOU C hβ D)
        (g : p1hgOU C hβ D → p1hgOU C hβ (D.cut ht hr hs)),
        (p1hgPoly C hβ (D.cut ht hr hs)).IsScDiffeoOn (p1hgPoly C hβ D) τ g univ (τ '' univ) ∧
        ∀ q, (τ q).down.1.1.1 = q.down.1.1.1 ∧
          (p1ttJ C hle (τ q).down.1).1 = (p1ttJ C hle q.down.1).1 ∧
          P1kjSameMap D.A β L u Θ ψ (p1ttJ C hle q.down.1).1 (ηC (p1ttJ C hle q.down.1).2)
            (ηC (p1ttJ C hle (τ q).down.1).2) := by
  obtain ⟨ε, hε, H⟩ := p1kj_two_amb (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
    (p1nb_glueCharts C) (p1nb_sigDisc C) h1 C.hδ0 C.hδ hW hβ hC (D := D.nod) hN le_rfl
    (y₀ := p1nbIncl C hle y₀) (by rw [p1nb_norm_incl]; exact hyr) hu
  refine ⟨ε, hε, fun t r s ht hr hs hte hre hse => ?_⟩
  obtain ⟨V, V', F, G, hV, hF, hV', hG, k1, k2, k3, k4, k5, -, k7, k8⟩ := H r s hr hs hre hse
  obtain ⟨z1, z2⟩ := k8 (p1to_eta_zero C hle hE y₀)
  have hz : ∀ z : ET 0, ηC (p1ttJ C hle z).2 (Sum.inl (pt 0)) = 0 := fun z =>
    p1to_eta_zero C hle hE z.2
  have hEF : ∀ z ∈ p1ttJ C hle ⁻¹' V, p1ttFv C hle F z ∈ ntEu C := fun z hzV =>
    p1kj_mem_ntEu hEc (z1 _ hzV (hz z))
  have hEG : ∀ z ∈ p1ttJ C hle ⁻¹' V', p1ttFv C hle G z ∈ ntEu C := fun z hzV =>
    p1kj_mem_ntEu hEc (z2 _ hzV (hz z))
  obtain ⟨oF, sF⟩ := p1kjTm_smooth hV hF hEF
  obtain ⟨oG, sG⟩ := p1kjTm_smooth hV' hG hEG
  have oG' : IsOpen (p1ttJ C hle ⁻¹' V' ∩ {z : ET 0 | D.κ₀ + z.1.1 ∈ ball D.κ₀ t}) :=
    oG.inter (isOpen_ball.preimage (continuous_const.add (continuous_fst.comp continuous_fst)))
  have m : ∀ z : ET 0, z ∈ p1hgO C hβ (D.cut ht hr hs) ↔ D.κ₀ + z.1.1 ∈ ball D.κ₀ t ∧
      p1ttJ C hle z ∈ 𝐎 (D.nod.cut hr hs) ∧ ‖(p1ttJ C hle z).1‖ < ntSpA1 C := fun z =>
    mem_p1kjT hle hβ
  obtain ⟨τ, g, hτ, hd⟩ := p1kj_emb (p1hg_isScRetract C hβ (D.cut ht hr hs))
    (p1hgO0 C hβ (D.cut ht hr hs)) (p1hg_isScRetract C hβ D) (p1hgO0 C hβ D)
    univ_prod_univ univ_prod_univ oF sF oG' (sG.of_subset (p1nsi_isScDomain oG') inter_subset_left)
    (fun z hz => k1 ((m z).1 hz).2.1)
    (fun z hz => by
      obtain ⟨a, b, c⟩ := (m z).1 hz
      obtain ⟨l1, l2⟩ := k2 _ b
      have e := p1kjTm_J (hEF z (k1 b))
      refine ⟨(mem_p1kjT hle hβ).2 ⟨ball_subset_ball hte a, ?_, ?_⟩, ?_, a⟩
      · rw [e]; exact l1
      · rw [e, (k7 _ b).1]; exact c
      · rw [mem_preimage, e]; exact l2)
    (fun z hz hzO => by
      obtain ⟨a, b, c⟩ := (mem_p1kjT hle hβ).1 hzO
      have l := k3 _ hz.1 b
      have e := p1kjTm_J (hEG z hz.1)
      refine (m _).2 ⟨hz.2, ?_, ?_⟩
      · rw [e]; exact l
      · rw [e, ← (k7 _ l).1, k5 _ hz.1 b]; exact c)
    (fun z hz => by
      obtain ⟨-, b, -⟩ := (m z).1 hz
      have e := p1kjTm_J (hEF z (k1 b))
      have hV2 : p1kjTm C hle F z ∈ p1ttJ C hle ⁻¹' V' := by
        rw [mem_preimage, e]; exact (k2 _ b).2
      exact p1kjT_ext (hle := hle) rfl (by rw [p1kjTm_J (hEG _ hV2), e, k4 _ b]))
    (fun z hz hzO => by
      obtain ⟨-, b, -⟩ := (mem_p1kjT hle hβ).1 hzO
      have e := p1kjTm_J (hEG z hz.1)
      have hV2 : p1kjTm C hle G z ∈ p1ttJ C hle ⁻¹' V := by
        rw [mem_preimage, e]; exact k1 (k3 _ hz.1 b)
      exact p1kjT_ext (hle := hle) rfl (by rw [p1kjTm_J (hEF _ hV2), e, k5 _ hz.1 b]))
  refine ⟨τ, g, hd, fun q => ?_⟩
  obtain ⟨-, b, -⟩ := (m q.down.1).1 q.down.2
  have e := p1kjTm_J (hEF q.down.1 (k1 b))
  rw [hτ, e]
  exact ⟨rfl, k7 _ b⟩

end Emb

/-! ## 3. The memoir's charts of the category of all stable maps -/

section Fam

variable {B : P1hiBase} {Q : P1hiExt B}

/-- The M-polyfold of the points `(λ, a, η)` with `|λ| < t`, `|a| < s`, `‖η‖ < r`. -/
abbrev p1kjPT (B : P1hiBase) (D : P1hgDat) : MPolyfold (p1hgOU B.CT isCutoff_stdCutoff D) :=
  p1hgPoly B.CT isCutoff_stdCutoff D

/-- The gluing parameter and the section of a point. -/
abbrev p1kjJT (B : P1hiBase) {D : P1hgDat} (q : p1hgOU B.CT isCutoff_stdCutoff D) : ℂ :=
  (p1ttJ B.CT B.T_hle q.down.1).1

/-- The section `η` of a point. -/
abbrev p1kjET (B : P1hiBase) {D : P1hgDat} (q : p1hgOU B.CT isCutoff_stdCutoff D) :
    Section E2 twoSpheres :=
  p1NEta (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono (p1nb_dense B.CT)
    (p1ttJ B.CT B.T_hle q.down.1).2

/-- **The stable map `⊕_a exp_u(Θη)`** with the modulus `κ` of the marked points. -/
def P1kjObjT {d : ℝ} (L : LocalAddition E2 S2) (u : twoSpheres.S → S2)
    (Θ : twoSpheres.S → E2 →L[ℝ] E2) (ψ : OpenPartialHomeomorph S2 E2) (l κ a : ℂ)
    (η : Section E2 twoSpheres) (α : StableMap omS2 3 3 d) : Prop :=
  (a = 0 → ∃ h : P1TripLam l κ, α.dom = p1TripDom0F l κ h ∧ HEq α.u (p1kjM L u Θ η)) ∧
  ∀ ha0 : a ≠ 0, ∃ (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ), α.dom = p1TripDomSaF a l κ ha0 ha h ∧
    HEq α.u fun x : S2 => p1kjGl ψ stdCutoff a (p1kjM L u Θ η) (nodeSa_mobInv (nodeSa_c a) x)

variable (Q) in
/-- **The memoir's chart at the centre `u`** with the modulus `κ₀` and the radii `t`, `r`, `s`, as a
uniformizer: its domain is the set of the `(λ, a, η)` with `|λ| < t`, `π_a η = η`, `|a| < s`,
`‖η‖ < r`, with its M-polyfold structure, its group is trivial, and its objects are the stable maps
`⊕_a exp_u(Θη)` with the modulus `κ₀ + λ`. -/
def P1kjChartT (L : LocalAddition E2 S2) (u : twoSpheres.S → S2) (Θ : twoSpheres.S → E2 →L[ℝ] E2)
    (ψ : OpenPartialHomeomorph S2 E2) (l κ₀ : ℂ) (t r s : ℝ) (Ψ : p1hmZCat.Uniformizer) : Prop :=
  ∃ (D : P1hgDat) (h : P1hiTok B D) (hc : P1hiTc B D.r D.t) (hq : Q.QT D) (ht : 0 < t) (hr : 0 < r)
    (hs : 0 < s) (τ : p1hgOU B.CT isCutoff_stdCutoff (D.cut ht hr hs) →
      (p1hiFam (Q := Q) (.T D h hc hq)).O) (hτ : Injective τ), D.κ₀ = κ₀ ∧
    Ψ = p1kjPull (p1hiFam (Q := Q) (.T D h hc hq)) (p1kjPT B (D.cut ht hr hs)) τ hτ ∧
    (∃ g, (p1kjPT B (D.cut ht hr hs)).IsScDiffeoOn (p1hiFam (Q := Q) (.T D h hc hq)).P τ g univ
      (τ '' univ)) ∧
    ∀ q : p1hgOU B.CT isCutoff_stdCutoff (D.cut ht hr hs),
      P1kjObjT L u Θ ψ l (κ₀ + q.down.1.1.1) (p1kjJT B q) (p1kjET B q)
        ((p1hiFam (Q := Q) (.T D h hc hq)).obj (τ q)).1

variable {L : LocalAddition E2 S2} {u : twoSpheres.S → S2} {Θ : twoSpheres.S → E2 →L[ℝ] E2}
  {ψ : OpenPartialHomeomorph S2 E2}

/-- **The memoir's chart is compatible with the family.** -/
theorem p1kjT_sub {l κ₀ : ℂ} {t r s : ℝ} {Ψ : p1hmZCat.Uniformizer}
    (h : P1kjChartT Q L u Θ ψ l κ₀ t r s Ψ) : P1kjSub (p1hiFam (B := B) (Q := Q)) Ψ := by
  obtain ⟨D, h, hc, hq, ht, hr, hs, τ, hτ, -, rfl, ⟨g, hd⟩, -⟩ := h
  exact p1kjPull_isSub hd

variable (B Q) in
/-- A normalized map lies in a chart of the family over `a = 0`, with given `l`, `κ₀`. -/
theorem p1kj_exists_DT {l κ₀ : ℂ} (hl : P1TripLam l κ₀) {w₀ w₁ : S2} {u : C(twoSpheres.S, S2)}
    (hu : u ∈ p1hiGoodT (B.CT.δ 0) w₀ w₁) : ∃ D : P1hgDat, P1hiTok B D ∧ P1hiTc B D.r D.t ∧
      Q.QT D ∧ D.l = l ∧ D.κ₀ = κ₀ ∧ ∃ y : (ntEuSc B.CT) 0, ‖y‖ < D.r ∧
        ∀ z, p1Mob (D.A.c z) (p1kjW (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono
          (p1nb_dense B.CT) (p1nbIncl B.CT B.T_hle y) z) = u z := by
  obtain ⟨rT, hrT, hTc⟩ := p1hi_exists_Tc B
  obtain ⟨r₁, hr₁, t₁, ht₁, hQ⟩ := (p1hiSmT_of_rad B.CT (Q := P1hiTc B) hrT one_pos
    fun r t _ h _ h' => hTc r h t h').and _ Q.smT
  have hop : IsOpen {k : ℂ | P1TripLam l k} := by
    have e : {k : ℂ | P1TripLam l k} = ({0}ᶜ ∩ {1}ᶜ) ∩ ({_k : ℂ | Real.exp (-2 * Real.pi) < ‖l‖} ∩
        {k | Real.exp (-2 * Real.pi) < ‖l * k‖}) := by
      ext k; simp only [P1TripLam, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_singleton_iff]
      tauto
    rw [e]
    exact (isOpen_compl_singleton.inter isOpen_compl_singleton).inter
      ((isOpen_lt continuous_const continuous_const).inter
        (isOpen_lt continuous_const (continuous_const.mul continuous_id).norm))
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hop κ₀ hl
  have ht : 0 < min t₁ (ρ / 2) := by positivity
  obtain ⟨T, -, hT⟩ := p1hi_countable_goodT B.CT B.T_hle B.T_hσ B.T_hE B.T_h1
    (Q := fun D => P1hiTc B D.r D.t ∧ Q.QT D) hr₁ hQ
    (l := l) (κ₀ := κ₀) ht (min_le_left _ _) (fun k hk => hb (by
      rw [mem_ball]; rw [mem_closedBall] at hk
      exact (hk.trans (min_le_right _ _)).trans_lt (by linarith))) w₀ w₁
  obtain ⟨⟨D, ⟨h1, h2, h3⟩, h4, h5, h6⟩, h7, hm⟩ := hT u hu
  obtain ⟨y, hy, he⟩ : ∃ y : (ntEuSc B.CT) 0, ‖y‖ < D.r ∧ p1hfMap0 D.A (p1NEta
    (p1nb_isStdNeck B.CT) B.CT.δ B.CT.h0 B.CT.hmono (p1nb_dense B.CT) (p1nbIncl B.CT B.T_hle y)) =
      u := hm
  exact ⟨D, h1, h2, h3, h4, h5, y, hy, fun z => congrFun he z⟩

variable (B Q) in
/-- **The memoir's chart exists for all small radii**, at every normalized smooth centre with the
three marked points on the ghost sphere. -/
theorem p1kjT_exists (hC : P1kjCen L u Θ ψ) (hc : Continuous u) {l κ₀ : ℂ} (hl : P1TripLam l κ₀)
    {w₀ w₁ : S2} (hu : (⟨u, hc⟩ : C(twoSpheres.S, S2)) ∈ p1hiGoodT (B.CT.δ 0) w₀ w₁) :
    ∃ ε > 0, ∀ t r s, 0 < t → 0 < r → 0 < s → t ≤ ε → r ≤ ε → s ≤ ε →
      ∃ Ψ, P1kjChartT Q L u Θ ψ l κ₀ t r s Ψ := by
  obtain ⟨D, h, hTc, hq, el, ek, y, hy, he⟩ := p1kj_exists_DT B Q hl hu
  subst el ek
  obtain ⟨ε, hε, H⟩ := p1kj_trip_emb B.T_hE B.T_hEc B.T_h1
    (p1hi_ndtWt : P1ndtWt B.CT.δ 1 Real.pi) isCutoff_stdCutoff hC hTc.rad.neck hy he
  refine ⟨min ε D.t, lt_min hε D.tpos, fun t r s ht hr hs hte hrε hsε => ?_⟩
  obtain ⟨τ, g, hd, hτ⟩ := H t r s ht hr hs (hte.trans (min_le_right _ _))
    (hrε.trans (min_le_left _ _)) (hsε.trans (min_le_left _ _))
  have hinj : Injective τ := fun x x' e => by
    rw [← hd.left_inv x (mem_univ _), e, hd.left_inv x' (mem_univ _)]
  refine ⟨_, D, h, hTc, hq, ht, hr, hs, τ, hinj, rfl, rfl, ⟨g, hd⟩, fun q => ?_⟩
  obtain ⟨e0, e1, e2, e3⟩ := hτ q
  set p := p1hgParC (hβ := isCutoff_stdCutoff) B.T_hle B.T_hE (τ q).down with hp
  have hκ : p.κ = D.κ₀ + q.down.1.1.1 := by
    change D.κ₀ + (τ q).down.1.1.1 = _; rw [e0]
  have hlam := p1hgOK_lam h p
  have hdom0 : ∀ κ (hk : P1TripLam D.l p.κ), p.κ = κ → ∃ hk' : P1TripLam D.l κ,
      p1TripDom0F D.l p.κ hk = p1TripDom0F D.l κ hk' := by rintro _ hk rfl; exact ⟨hk, rfl⟩
  refine ⟨fun a0 => ?_, fun a0 => ?_⟩
  · have a0' : p.x.1.1 = 0 := e1.trans a0
    obtain ⟨k1, k2⟩ := p1hgObj_zero_dom_u h p a0'
    obtain ⟨hk', k3⟩ := hdom0 _ hlam hκ
    exact ⟨hk', k1.trans k3, k2.trans (heq_of_eq (e2 a0))⟩
  · have a0' : p.x.1.1 ≠ 0 := fun h => a0 (e1.symm.trans h)
    obtain ⟨k1, k2⟩ := p1hgObj_ne_dom_u h p a0'
    have key : ∀ (a' a κ' κ : ℂ) (h1 : a' ≠ 0) (h2 : ‖a'‖ < 1 / 2) (h3 : a ≠ 0)
        (h4 : P1TripLam D.l κ') (_ : a' = a) (_ : κ' = κ),
        ∃ (ha : ‖a‖ < 1 / 2) (hk : P1TripLam D.l κ),
          p1TripDomSaF a' D.l κ' h1 h2 h4 = p1TripDomSaF a D.l κ h3 ha hk := by
      rintro a' _ κ' _ h1 h2 h3 h4 rfl rfl; exact ⟨h2, h4, rfl⟩
    obtain ⟨ha, hk, k3⟩ := key _ _ _ _ a0' (p1hg_a_half p) a0 hlam e1 hκ
    refine ⟨ha, hk, k1.trans k3, k2.trans (heq_of_eq (funext fun x => ?_))⟩
    have k4 := congrFun (e3 a0) (nodeSa_mobInv (nodeSa_c (p1kjJT B q)) x)
    refine Eq.trans ?_ k4
    have e1' : p.x.1.1 = p1kjJT B q := e1
    unfold p1hfMapSa
    rw [e1']
    rfl

end Fam

end GWMemoir
