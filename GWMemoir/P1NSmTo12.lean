import GWMemoir.P1NSmTo11

/-!
# The ghost-bubble chart and the smooth chart: the section part as a composition

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56) and
Lemma 3.17 (p. 72), for the chart map `N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`, with the cut-off
`β = stdCutoff` of the gluing.

At a point `q = (a, η)` of the overlap the section part `ξ = τ(q).2` of the chart map is the
value of the composition operator `p1nsF g` of `GWMemoir.P1NSmTo5` with the coefficients of
`GWMemoir.P1NSmTo10`, at any input `X = (λ(q), v₁, v₂, ·)` with `v₁` representing
`A_q = ψ ι η ∘ Θ_a` and `v₂` representing `ι Z_q` (`GWMemoir.P1NSmTo9`), as soon as the cut-off
`ρ` of the parameters is `1` at `λ(q)`.  The other cut-offs are `1` at the actual data:
`|K| = 1` (`norm_p1nsKE`), and `⟪y, Y⟫ ≥ 1/(1 + K r')` with `K = p1IncK` the constant of the
sup bound (`p1_incD_sup_bound`), since `Y = ex_y(ξ(y))` and `‖ξ‖ < r'`
(`p1ns_inner_ex_ge`); the margin `m = 1/(2(1 + K r'))` is uniform on the overlap.

* `p1ns_inner_ex_ge`: `⟪y, ex_y(v)⟫ ≥ 1/(1 + K)` for `|ι v| ≤ K`;
* `p1nsMg`, `p1nsMg_pos`: the margin;
* `p1ns_isRep_unique`: blocks of the atlas of `S²` are determined by the section they represent;
* **`p1ns_F_eq_xi`**: `p1nsF g X = τ(q).2` in the section space.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The margin -/

/-- **`⟪y, ex_y(v)⟫ ≥ 1/(1 + K)`** when `|ι v| ≤ K`. -/
lemma p1ns_inner_ex_ge (y : S2) (v : E2) {K : ℝ} (hK : ‖incD y v‖ ≤ K) :
    1 / (1 + K) ≤ inner ℝ (y : E3) ((ncM_ex ⟨y, v⟩ : S2) : E3) := by
  rw [ncM_ex_coe, inner_smul_right, ncM_inner_lift, mul_one]
  have hpos : 0 < ‖(y : E3) + incD y v‖ := norm_pos_iff.2 (ncM_lift_ne_zero y v)
  have hle : ‖(y : E3) + incD y v‖ ≤ 1 + K :=
    (norm_add_le _ _).trans (by rw [norm_eq_of_mem_sphere y]; linarith)
  rw [one_div]
  exact inv_anti₀ hpos hle

/-- **The margin** `m = 1/(2(1 + K r'))` of the inner product on the overlap. -/
def p1nsMg (As : SectionAtlas (E := E2) sphere3 ncMU) (r' : ℝ) : ℝ :=
  1 / (2 * (1 + p1IncK As * r'))

lemma p1nsMg_pos (As : SectionAtlas (E := E2) sphere3 ncMU) {r' : ℝ} (hr' : 0 < r') :
    0 < p1nsMg As r' := by
  have := mul_nonneg (p1IncK_nonneg As) hr'.le
  unfold p1nsMg
  positivity

lemma two_p1nsMg (As : SectionAtlas (E := E2) sphere3 ncMU) (r' : ℝ) :
    2 * p1nsMg As r' = 1 / (1 + p1IncK As * r') := by
  unfold p1nsMg
  rw [mul_one_div, ← div_div, div_self two_ne_zero]

/-- Blocks of an atlas of `S²` are determined by the section they represent. -/
lemma p1ns_isRep_unique {A : SectionAtlas (E := E2) sphere3 ncMU} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
    {hmono : StrictMono δ}
    {η : Section E2 sphere3} {v w : (blocks A δ h0 hmono) 0} (h : IsRep η v) (h' : IsRep η w) :
    v = w :=
  Prod.ext (funext fun ik => H_ext_ae ((h.1 ik.1 ik.2).trans (h'.1 ik.1 ik.2).symm))
    (funext fun jk => (isEmpty_neck_of_nodes_empty rfl A).elim jk.1)

/-! ## 2. The identity -/

section Id

variable {c : p1Conf3} {r : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {hβ : IsCutoff stdCutoff}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦN" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- The reconstruction of the constant atlas on blocks representing `w`: the coordinates of
`w`, times `χ`. -/
lemma p1ns_rec_rep (GB : GlueData (p1nsCst E3 As)) {w : Section E3 sphere3}
    {v : (blocks (p1nsCst E3 As) δs h0s hmonos) 0} (hv : IsRep (A := p1nsCst E3 As) w v)
    (i : Fin As.nd) (l : Fin (Module.finrank ℝ E3)) :
    (H.val ((p1nsRecOp GB δs h0s hmonos 0 v).1 (i, l)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      chiP p * crd l (w (sphere3.discPt (As.center i) (As.ε i) p)) := by
  filter_upwards [recOp_rep sphere3_chartsOnto (contMDiff_const (c := (0 : E3)))
    (p1nsCst_discsInCharts As) GB δs h0s hmonos hv i l] with p hp
  rw [show p1nsRecOp GB δs h0s hmonos 0 v = recOp sphere3_chartsOnto
    (contMDiff_const (c := (0 : E3))) (p1nsCst_discsInCharts As) GB δs h0s hmonos 0 v from rfl,
    hp]
  change chiP p * crd l (tangentCoordChange 𝓘(ℝ, E3) (0 : E3) (0 : E3) (0 : E3) _) = _
  rw [tangentCoordChange_self (mem_extChartAt_source _)]

/-- **On the overlap the composition operator gives the section part of the chart map**: for
the chart with `β = stdCutoff`, `q ∈ V`, `X = (λ(q), v₁, v₂, ·)` with `v₁ ~ A_q`, `v₂ ~ ι Z_q`
and `ρ(λ(q)) = 1`,
`p1nsF g X = τ(q).2`, for every margin `0 < m ≤ p1nsMg`. -/
theorem p1ns_F_eq_xi (GB : GlueData (p1nsCst E3 As))
    {ρ : (Fin 8 → ℝ) → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hρs : tsupport ρ ⊆ p1nsLamU s c)
    {m : ℝ} (hm : 0 < m) (hmM : m ≤ p1nsMg As r') {q : (ΦN).O} (hq : q ∈ p1nstV (ΦN) (Φs))
    {X : (p1nsX 8 As δs h0s hmonos) 0}
    (hXl : (X.1 : Fin 8 → ℝ) = p1nsLamL hA δ h0 hmono hD s q.down.1)
    (hX1 : IsRep (A := p1nsCst E3 As) (p1nsAq hA δ h0 hmono hD s q.down.1) X.2.1)
    (hX2 : IsRep (A := p1nsCst E3 As)
      (fun y => p1nsI23 (p1nsZq hA δ h0 hmono hD s q.down.1 y)) X.2.2.1)
    (hρ1 : ρ (p1nsLamL hA δ h0 hmono hD s q.down.1) = 1) :
    p1nsF hAs GB δs h0s hmonos (p1nsCoefG s c As hρ hρs hm) X =
      (p1ssXi hAs δs h0s hmonos (p1nstTau (ΦN) (Φs) q)).1 := by
  set ξ := p1ssXi hAs δs h0s hmonos (p1nstTau (ΦN) (Φs) q) with hξdef
  set η := p1H0Sec hAs δs h0s hmonos ξ.1 with hηdef
  obtain ⟨hηc, hηr⟩ := p1H0Sec_spec hAs δs h0s hmonos ξ.1
  set x := q.down.1 with hxdef
  set a := x.1 with hadef
  set η0 := p1NEta hA δ h0 hmono hD x.2 with hη0def
  set ζ := p1nsZeta p1nsChit η0 with hζdef
  have hζ1 : ∀ y : S2, 1 / 2 ≤ p1nsHt y → ζ (Sum.inl y) = tangentCoordChange 𝓘(ℝ, E2) y
      (pt 2 : S2) y (η0 (Sum.inl y)) := fun y hy => p1nsZeta_neck η0 hy
  have hζ2 : ∀ z : S2, ζ (Sum.inr z) = η0 (Sum.inr z) := fun z => rfl
  have hAf : ∀ y : S2, p1nsHt y ≤ 4 / 5 → p1nsAf η0 y = incD y (η0 (Sum.inl y)) :=
    fun y hy => p1nsAf_far η0 hy
  obtain ⟨ha0, hxi⟩ := p1nst_tau_xi_eq_KE (hβ := hβ) s h hS h1 hN hr' hrR' h₂ hq hζ1 hζ2 hAf
  have hΛ : a ∈ t4kΛ := p1ns_mem_t4kΛ q.down ha0
  -- the `Conf₃` component
  have hconf : p1nsConf s c (p1nstEvLin hA δ h0 hmono hD s x) = (p1nstTau (ΦN) (Φs) q).1 :=
    p1nsConf_eq s c ((p1nst_tau_fst s h hS h1 hN hr' hrR' h₂ hq).trans (p1nfEv_eq_G s c x))
  -- the norm of `ξ`
  have hξn : ‖ξ.1.1‖ < r' := p1ss_xi_lt _
  -- the representation
  have hrep : IsRep η
      (p1nsSB GB δs h0s hmonos (p1nsCoefG s c As hρ hρs hm) 0 X) := by
    refine ⟨fun i k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl As).elim j⟩
    filter_upwards [coeFn_p1nsSB GB δs h0s hmonos (p1nsCoefG s c As hρ hρs hm)
        0 X (i, k),
      ae_all_iff.2 fun l => p1ns_rec_rep GB hX1 i l,
      ae_all_iff.2 fun l => p1ns_rec_rep GB hX2 i l] with p hp h1p h2p
    change (H.val ((p1nsSB GB δs h0s hmonos _ 0 X).1 (i, k)) : ℝ × ℝ → ℝ) p = _
    rw [hp]
    set z := As.center i
    set ε := As.ε i
    set y := sphere3.discPt z ε p with hydef
    change discCut p * p1nsG s c z ε ρ m k _ =
      discCut p * crd k (tangentCoordChange 𝓘(ℝ, E2) y z y (η y))
    by_cases hdc : discCut p = 0
    · rw [hdc, zero_mul, zero_mul]
    have hchi : chiP p = 1 := by
      have e := discCut_mul_chiP p
      have : discCut p * (chiP p - 1) = 0 := by rw [mul_sub, e, mul_one, sub_self]
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hdc)
    set P := p1nsPt GB δs h0s hmonos 0 (X.1 : Fin 8 → ℝ) (p1nsV X) i p with hPdef
    -- the readings
    have hlam : p1nsLamOf P = p1nsLamL hA δ h0 hmono hD s x := by
      funext j
      change (X.1 : Fin 8 → ℝ) j * chiP p = _
      rw [hchi, mul_one, hXl]
    have hpt : p1nsPtOf P = p := by
      change (chiP p * (if (0 : Fin 2) = 0 then p.1 else p.2),
        chiP p * (if (1 : Fin 2) = 0 then p.1 else p.2)) = p
      rw [hchi]
      simp
    have hAv : p1nsAOf P = p1nsAq hA δ h0 hmono hD s x y := by
      refine p1nsAOf_eq P fun l => ?_
      change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
      rw [h1p l, hchi, one_mul]
    have hZv : p1nsZOf P = p1nsZq hA δ h0 hmono hD s x y := by
      refine p1nsZOf_eq P fun l => ?_
      change (H.val ((p1nsRecOp GB δs h0s hmonos 0 X.2.2.1).1 (i, l)) : ℝ × ℝ → ℝ) p = _
      rw [h2p l, hchi, one_mul]
    have hdata : p1nsData s c z ε P = (a, (p1nstTau (ΦN) (Φs) q).1, p1nsPl z ε p,
        p1nsAf η0 (p1nsTh s a y), nodeSec_G stdCutoff a ζ (p1nsTh s a y)) := by
      unfold p1nsData
      rw [hlam, hpt, hAv, hZv, p1nsEnc_symm_lam, hconf]
      rfl
    have hy : (extChartAt 𝓘(ℝ, E2) z).symm (p1nsPl z ε p) = y := rfl
    -- the blended point
    have hKE : p1nsKEd s z (p1nsData s c z ε P) = p1nsKE stdCutoff a (p1nsTh s a y)
        (p1nsAf η0 (p1nsTh s a y)) (nodeSec_G stdCutoff a ζ (p1nsTh s a y)) := by
      rw [hdata]
      unfold p1nsKEd
      simp only
      rw [← p1nsTh_eq_f s hΛ]
      rfl
    have hKn : ‖p1nsKEd s z (p1nsData s c z ε P)‖ ^ 2 = 1 := by
      rw [hKE, norm_p1nsKE isCutoff_stdCutoff hΛ η0 hζ1 hζ2 _ (hAf _), one_pow]
    -- the normalized point
    set Yn := p1MobInv (p1nstTau (ΦN) (Φs) q).1 (p1Mob c (retr (p1nsKE stdCutoff a
      (p1nsTh s a y) (p1nsAf η0 (p1nsTh s a y)) (nodeSec_G stdCutoff a ζ (p1nsTh s a y)))))
      with hYndef
    have hYf : p1nsYf stdCutoff s c z (p1nsData s c z ε P) = Yn := by
      rw [hdata]
      unfold p1nsYf
      simp only
      rw [← p1nsTh_eq_f s hΛ]
      rfl
    have hhemi : Yn ∈ ncM_hemi y :=
      p1nst_KE_hemi (hβ := hβ) s h hS h1 hN hr' hrR' h₂ hq hζ1 hζ2 hAf y
    have hηy : η y = ncM_exInv y Yn := hxi y
    have hYex : ncM_ex ⟨y, η y⟩ = Yn := by rw [hηy]; exact ncM_ex_exInv hhemi
    have hinc : ‖incD y (η y)‖ ≤ p1IncK As * r' :=
      (p1_incD_sup_bound hηc hηr y).trans
        (mul_le_mul_of_nonneg_left hξn.le (p1IncK_nonneg As))
    have hInd : 2 * p1nsMg As r' ≤ p1nsInd s c z (p1nsData s c z ε P) := by
      rw [two_p1nsMg]
      unfold p1nsInd
      rw [hYf, hdata]
      rw [show s2Inc z (p1nsPl z ε p) = (show S2 from y).1 from rfl, ← hYex]
      exact p1ns_inner_ex_ge y (η y) hinc
    -- the value
    have hval : crd k (p1nsXiF stdCutoff s c z (p1nsData s c z ε P)) =
        crd k (tangentCoordChange 𝓘(ℝ, E2) y z y (η y)) := by
      rw [hdata]
      have e := p1nst_tcc_xi_eq (hβ := hβ) s h hS h1 hN hr' hrR' h₂ hq hζ1 hζ2 hAf z
        (p1nsPl z ε p)
      exact congrArg (crd k) e.symm
    unfold p1nsG p1nsGt
    rw [hpt, hchi, hlam, hρ1, hKn, p1nsRK_one (by norm_num),
      p1nsSig_one hm ((mul_le_mul_of_nonneg_left hmM (by norm_num)).trans hInd), hval]
    ring
  have hmem : p1nsSB GB δs h0s hmonos (p1nsCoefG s c As hρ hρs hm) 0 X =
      ξ.1.1 := p1ns_isRep_unique hrep hηr
  have hsec : p1nsSB GB δs h0s hmonos (p1nsCoefG s c As hρ hρs hm) 0 X ∈
      sectionSpace As δs h0s hmonos := by
    rw [hmem]
    exact ξ.1.2
  apply Subtype.ext
  rw [p1nsF_coe_of_mem hAs GB δs h0s hmonos _ hsec, hmem]

end Id

end GWMemoir
