import GWMemoir.P1Prop3

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the charts `N_{s,j}`, `T_j` off the overlap at `a ≠ 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (the chart
family is Hausdorff and proper), for the family `P1GData2` and the field `ends` of `P1G2Proper`
(`GWMemoir.P1Glob2T3`) at the ghost-bubble charts `N_{s,j}` and the charts `T_j` at `D₁₂₃`: the
closure inputs `P1G2EndsGl` of `GWMemoir.P1Prop2` and `P1G2EndsGlT` of `GWMemoir.P1Prop3` hold
at every point of the smooth chart.

## The overlap through the composition operator

At a point `q = (a, η)` of `N_s` with `0 < |a| < 1/2` whose triple of values `p(q)` lies in
`Conf₃`, the proof of `isOpen_p1nstV` (`GWMemoir.P1NSmTo16`) builds, on a neighbourhood of `q`,
the inputs `X` of the composition operator and its `H₀` component `F` (continuous there), and the
inner products `⟪y, Y_{q'}(y)⟫` of the normalized points (`p1nsIP`).  For a point of the overlap
`V` the inner products are at least `2m` (`p1propG_mar`, `m = p1nsMg`) and `F(q') = ξ(τ(q'))`
(`p1ns_F_eq_xi`).  At `q` itself, if the inner products are at least `2m` and `|F(q)| < r'`, then
`q ∈ V` (the end of the proof of `p1nst_V_mem_nhds`).  So at a point `q ∉ V` with `a ≠ 0` one of
the following holds, and each persists near `q`:

* `p(q)` is outside the closed `ρ`-ball around `o₁`: near `q` the values stay outside it;
* some inner product at `q` is `< 2m`: near `q` it stays `< 2m`, so no point near `q` is in `V`;
* `|F(q)| ≥ r' > R`: near `q`, `|F| > R`, so `|ξ(τ(q'))| > R` on `V`.

**`p1propG_closed`**: every point `q ∉ V` with `a ≠ 0` has a neighbourhood whose objects are
isomorphic to no object `Ψ_sm(p, ξ)` with `d(p, o₁) < ρ` and `|ξ| < R`, for `R < r'` and a closed
ball `B̄(o₁, ρ)` inside `Conf₃`.  **`p1propGT_closed`** is the same statement for the charts at
`D₁₂₃`, with the inputs of the proof of `p1tst_V_mem_nhds` (`GWMemoir.P1TSmTo12`).

## For the family

* **`p1prop_endsGl`**: `P1G2EndsGl D s j o` for every `o`;
* **`p1prop_endsGlT`**: `P1G2EndsGlT D j o` for every `o`, and **`p1prop_ends_T_all`**: the
  field `ends` of `P1G2Proper` at `T_j`, at every point of the smooth chart;
* **`p1prop_ends_N_all`**: the field `ends` of `P1G2Proper` at `N_{s,j}` and `o`, when
  `o_m ≠ c₁` or `d(c₁, c₀) > εN` (`m` the main label, `c = cN s j`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Off the overlap at `a ≠ 0` -/

section GlN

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

/-- **The inner products at a point of the overlap are at least `2m`**, `m = p1nsMg As r'`:
`⟪y, ex_y(ξ(y))⟫ ≥ 1/(1 + K r')` for `|ξ| < r'`. -/
theorem p1propG_mar {q : (ΦN).O} (hq : q ∈ p1nstV (ΦN) (Φs)) (y : S2) :
    2 * p1nsMg As r' ≤ p1nsIP s c (q.down.1.1,
      p1nsConf s c (p1nstEvLin hA δ h0 hmono hD s q.down.1), y,
      p1nsAq hA δ h0 hmono hD s q.down.1 y, p1nsZq hA δ h0 hmono hD s q.down.1 y) := by
  have ha0 := p1nst_V_ne_zero s h hS h1 hN hr' hrR' h₂ hq
  have ha₀ : q.down.1.1 ∈ t4kΛ := p1ns_mem_t4kΛ q.down ha0
  set x₀ := q.down.1 with hx₀def
  have hτ₀ : p1Pt (p1nstTau (ΦN) (Φs) q).1 =
      p1nstEvG s c (p1nstEvLin hA δ h0 hmono hD s x₀) :=
    (p1nst_tau_fst s h hS h1 hN hr' hrR' h₂ hq).trans (p1nfEv_eq_G s c x₀)
  set p₀ := p1nsConf s c (p1nstEvLin hA δ h0 hmono hD s x₀) with hp₀def
  have hp₀ : p₀ = (p1nstTau (ΦN) (Φs) q).1 := p1nsConf_eq s c hτ₀
  set ξ := p1ssXi hAs δs h0s hmonos (p1nstTau (ΦN) (Φs) q)
  set η := p1H0Sec hAs δs h0s hmonos ξ.1
  obtain ⟨hηc, hηr⟩ := p1H0Sec_spec hAs δs h0s hmonos ξ.1
  set η0 := p1NEta hA δ h0 hmono hD x₀.2
  obtain ⟨-, hxi⟩ := p1nst_tau_xi_eq_KE (hβ := hβ) s h hS h1 hN hr' hrR' h₂ hq
    (fun y hy => p1nsZeta_neck η0 hy) (fun z => rfl) (fun y hy => p1nsAf_far η0 hy)
  have hhemi := p1nst_KE_hemi (hβ := hβ) s h hS h1 hN hr' hrR' h₂ hq
    (fun y hy => p1nsZeta_neck η0 hy) (fun z => rfl) (fun y hy => p1nsAf_far η0 hy) y
  have hYn : p1nsYS s c (x₀.1, p₀, y, p1nsAq hA δ h0 hmono hD s x₀ y,
      p1nsZq hA δ h0 hmono hD s x₀ y) = p1MobInv (p1nstTau (ΦN) (Φs) q).1
        (p1Mob c (retr (p1nsKE stdCutoff x₀.1 (p1nsTh s x₀.1 y)
          (p1nsAf η0 (p1nsTh s x₀.1 y))
          (nodeSec_G stdCutoff x₀.1 (p1nsZeta p1nsChit η0) (p1nsTh s x₀.1 y))))) := by
    change p1MobInv p₀ (p1Mob c (retr (p1nsKE stdCutoff x₀.1 (p1nsThf s (x₀.1, y))
      (p1nsAq hA δ h0 hmono hD s x₀ y) (p1nsZq hA δ h0 hmono hD s x₀ y)))) = _
    rw [← hp₀, ← p1nsTh_eq_f s ha₀]
    rfl
  have hYex : ncM_ex ⟨y, η y⟩ = p1nsYS s c (x₀.1, p₀, y, p1nsAq hA δ h0 hmono hD s x₀ y,
      p1nsZq hA δ h0 hmono hD s x₀ y) := by
    have hxy := hxi y
    change η y = _ at hxy
    rw [hYn, hxy]
    exact ncM_ex_exInv hhemi
  have hinc : ‖incD y (η y)‖ ≤ p1IncK As * r' :=
    (p1_incD_sup_bound hηc hηr y).trans
      (mul_le_mul_of_nonneg_left (p1ss_xi_lt _).le (p1IncK_nonneg As))
  rw [two_p1nsMg]
  unfold p1nsIP
  rw [← hYex]
  exact p1ns_inner_ex_ge y (η y) hinc

/-- **The triple of values of a point of the overlap is the `Conf₃` component of `τ`.** -/
lemma p1propG_tri {q : (ΦN).O} (hq : q ∈ p1nstV (ΦN) (Φs)) :
    p1nsTri s c (p1nstEvLin hA δ h0 hmono hD s q.down.1) =
      ((p1nstTau (ΦN) (Φs) q).1 : S2 × S2 × S2) := by
  have hτ : p1Pt (p1nstTau (ΦN) (Φs) q).1 =
      p1nstEvG s c (p1nstEvLin hA δ h0 hmono hD s q.down.1) :=
    (p1nst_tau_fst s h hS h1 hN hr' hrR' h₂ hq).trans (p1nfEv_eq_G s c q.down.1)
  rw [p1nsTri, ← hτ]
  rfl

lemma p1propG_continuous_tri :
    Continuous (p1nsTri s c) := by
  have h := (contMDiff_p1nstEvG s c).continuous
  exact (continuous_apply 0 |>.comp h).prodMk
    ((continuous_apply 1 |>.comp h).prodMk (continuous_apply 2 |>.comp h))

/-- **Off the overlap at `a ≠ 0`**: for `R < r'` and a closed ball `B̄(o₁, ρ)` of `(S²)³` inside
`Conf₃`, every point `q₀ ∉ V` of `N_s` with `a ≠ 0` has a neighbourhood whose objects are
isomorphic to no object `Ψ_sm(p, ξ)` with `d(p, o₁) < ρ` and `|ξ| < R`. -/
theorem p1propG_closed (o₁ : S2 × S2 × S2) {ρ R : ℝ}
    (hρc : ∀ t : S2 × S2 × S2, dist t o₁ ≤ ρ → t ∈ p1Conf3) (hR : R < r')
    {q₀ : (ΦN).O} (ha0 : q₀.down.1.1 ≠ 0) (hq₀ : q₀ ∉ p1nstV (ΦN) (Φs)) :
    ∀ᶠ q in 𝓝 q₀, ∀ z : (Φs).O, dist (z.1 : S2 × S2 × S2) o₁ < ρ →
      ‖p1ssXi hAs δs h0s hmonos z‖ < R →
        IsEmpty (StableMap.Iso ((ΦN).obj q).1 ((Φs).obj z).1) := by
  have hπ : Continuous fun q : (ΦN).O =>
      (q.down.1 : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  have hiso : ∀ (q : (ΦN).O) (z : (Φs).O),
      Nonempty (StableMap.Iso ((ΦN).obj q).1 ((Φs).obj z).1) →
        q ∈ p1nstV (ΦN) (Φs) ∧ p1nstTau (ΦN) (Φs) q = z := fun q z ⟨f⟩ =>
    ⟨⟨z, ⟨f⟩⟩, (p1nstTau_eq_of_iso f).symm⟩
  set x₀ := q₀.down.1 with hx₀def
  set w₀ := p1nstEvLin hA δ h0 hmono hD s x₀ with hw₀def
  by_cases hT : dist (p1nsTri s c w₀) o₁ ≤ ρ
  swap
  · -- the triple of values is far from `o₁`
    have hc : ContinuousAt (fun q : (ΦN).O =>
        p1nsTri s c (p1nstEvLin hA δ h0 hmono hD s q.down.1)) q₀ :=
      ((p1propG_continuous_tri s).comp
        ((p1nstEvLin hA δ h0 hmono hD s).continuous.comp hπ)).continuousAt
    filter_upwards [continuousAt_const.eventually_lt (hc.dist continuousAt_const)
      (not_le.1 hT)] with q hq z hz _
    refine ⟨fun f => ?_⟩
    obtain ⟨hqV, hτ⟩ := hiso q z ⟨f⟩
    have e := p1propG_tri s h hS h1 hN hr' hrR' h₂ hqV
    rw [hτ] at e
    change ρ < dist (p1nsTri s c (p1nstEvLin hA δ h0 hmono hD s q.down.1)) o₁ at hq
    rw [e] at hq
    linarith
  have hw₀ : p1nsTri s c w₀ ∈ p1Conf3 := hρc _ hT
  have ha₀ : x₀.1 ∈ t4kΛ := p1ns_mem_t4kΛ q₀.down ha0
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  obtain ⟨B, hBo, ha₀B, hBΛ, X, hXs, hXp⟩ :=
    p1ns_exists_inputs hA δ h0 hmono hD hG h1 As δs h0s hmonos s ha₀
  set l₀ := p1nsLamL hA δ h0 hmono hD s x₀ with hl₀def
  have hl₀ : l₀ ∈ p1nsLamU s c := by
    refine ⟨?_, ?_⟩
    · rw [hl₀def, p1nsEnc_symm_lam]; exact ha₀
    · rw [hl₀def, p1nsEnc_symm_lam]; exact hw₀
  obtain ⟨R₁, hR₁, hR₁s⟩ := Metric.isOpen_iff.1 (isOpen_p1nsLamU s c) l₀ hl₀
  let ρb : ContDiffBump l₀ := ⟨R₁ / 4, R₁ / 2, by positivity, by linarith⟩
  have hρ : ContDiff ℝ ∞ (ρb : (Fin 8 → ℝ) → ℝ) := ρb.contDiff (n := ⊤)
  have hρs : tsupport (ρb : (Fin 8 → ℝ) → ℝ) ⊆ p1nsLamU s c := by
    rw [ρb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R₁ / 2 < R₁; linarith)).trans hR₁s
  have hM : 0 < p1nsMg As r' := p1nsMg_pos As hr'
  have hm' : 0 < p1nsMg As r' / 2 := by positivity
  set g := p1nsCoefG s c As hρ hρs hm'
  set Ft : ((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0 →
      (p1H0 hAs δs h0s hmonos) 0 := fun x =>
    p1H0Proj hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos g (X x)) with hFtdef
  have hd := isScDomain_famDom (X := (p1NEuSc hA δ h0 hmono hD)) hBo
  have hFt : IsScSmooth (famDom (p1NEuSc hA δ h0 hmono hD) B) Ft :=
    ((p1H0Proj hAs δs h0s hmonos).isScSmooth (isScDomain_univ _)).comp hd (isScDomain_univ _)
      ((p1nsF_isScSmooth hAs GB δs h0s hmonos g isOpen_univ).comp hd (isScDomain_univ _) hXs
        (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hFtc : ContinuousOn Ft (famDom (p1NEuSc hA δ h0 hmono hD) B) := (hFt 0).continuousOn_base
  have hXc : ContinuousOn X (famDom (p1NEuSc hA δ h0 hmono hD) B) := (hXs 0).continuousOn_base
  have hdo : IsOpen (famDom (p1NEuSc hA δ h0 hmono hD) B) := hBo.preimage continuous_fst
  have hx₀d : x₀ ∈ famDom (p1NEuSc hA δ h0 hmono hD) B := ha₀B
  obtain ⟨hXl₀, hX1₀, hX2₀, -⟩ := hXp x₀ ha₀B
  have hρ1₀ : (ρb : (Fin 8 → ℝ) → ℝ) l₀ = 1 :=
    ρb.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  set p₀ := p1nsConf s c w₀ with hp₀def
  -- the conditions near `q₀`
  have ev1 : ∀ᶠ q : (ΦN).O in 𝓝 q₀, q.down.1 ∈ famDom (p1NEuSc hA δ h0 hmono hD) B :=
    hπ.continuousAt.preimage_mem_nhds (hdo.mem_nhds hx₀d)
  have ev2 : ∀ᶠ q : (ΦN).O in 𝓝 q₀,
      p1nsLamL hA δ h0 hmono hD s q.down.1 ∈ Metric.ball l₀ (R₁ / 4) :=
    ((p1nsLamL hA δ h0 hmono hD s).continuous.comp hπ).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds l₀ (by positivity))
  by_cases hmar : ∀ y : S2, 2 * p1nsMg As r' ≤ p1nsIP s c (x₀.1, p₀, y,
      p1nsAq hA δ h0 hmono hD s x₀ y, p1nsZq hA δ h0 hmono hD s x₀ y)
  · by_cases hF : ‖Ft x₀‖ < r'
    · -- `q₀` would lie in the overlap
      exfalso
      apply hq₀
      have hmar' : ∀ y : S2, 2 * (p1nsMg As r' / 2) ≤
          inner ℝ (y : E3) ((p1nsYx c hA δ h0 hmono hD s x₀ y : S2) : E3) := by
        intro y
        have hy := hmar y
        change 2 * (p1nsMg As r' / 2) ≤ p1nsIP s c (x₀.1, p₀, y,
          p1nsAq hA δ h0 hmono hD s x₀ y, p1nsZq hA δ h0 hmono hD s x₀ y)
        linarith
      have hhemi : ∀ y : S2, p1nsYx c hA δ h0 hmono hD s x₀ y ∈ ncM_hemi y := fun y =>
        lt_of_lt_of_le (by positivity) (hmar' y)
      have hrep := p1ns_SB_isRep s GB hρ hρs hm' ha₀ hXl₀ hX1₀ hX2₀ hρ1₀ hmar'
      have hξc := p1ns_isContSection_exInv (p1ns_continuous_Yx (c := c) s ha₀) hhemi
      have hsec : p1nsSB GB δs h0s hmonos g 0 (X x₀) ∈ sectionSpace As δs h0s hmonos :=
        Submodule.le_topologicalClosure _ ⟨_, hξc, fun a b hab => by
          rw [show sphere3.nodes = ∅ from rfl] at hab; exact hab.elim, hrep⟩
      have hF1 := p1nsF_coe_of_mem hAs GB δs h0s hmonos g hsec
      have hrepF : IsRep (fun y : sphere3.S => ncM_exInv y (p1nsYx c hA δ h0 hmono hD s x₀ y))
          (p1nsF hAs GB δs h0s hmonos g (X x₀)).1 := by
        rw [hF1]; exact hrep
      have hYN : ∀ y : S2, p1nsYx c hA δ h0 hmono hD s x₀ y =
          p1nstNorm c stdCutoff s q₀.down ha0 p₀ y := by
        intro y
        rw [p1nstNorm_eq_KE (hβ := hβ) s q₀.down ha0 p₀ (fun y hy => p1nsZeta_neck _ hy)
          (fun z => rfl) (fun y hy => p1nsAf_far _ hy) y]
        change p1nsYS s c (x₀.1, p₀, y, p1nsAq hA δ h0 hmono hD s x₀ y,
          p1nsZq hA δ h0 hmono hD s x₀ y) = _
        unfold p1nsYS
        rw [← p1nsTh_eq_f s ha₀]
        rfl
      have hev : ∀ i, p1Pt p₀ i = p1nfEv hA δ h0 hmono hD s c q₀.down.1.2 i := by
        have hv : ((p₀ : p1Conf3) : S2 × S2 × S2) = p1nsTri s c w₀ := p1nsConf_val s c hw₀
        intro i
        rw [p1nfEv_eq_G]
        fin_cases i
        · change ((p₀ : p1Conf3) : S2 × S2 × S2).1 = _
          rw [hv]; rfl
        · change ((p₀ : p1Conf3) : S2 × S2 × S2).2.1 = _
          rw [hv]; rfl
        · change ((p₀ : p1Conf3) : S2 × S2 × S2).2.2 = _
          rw [hv]; rfl
      have hvan : ∀ i, ncM_exInv (pt i) (p1nsYx c hA δ h0 hmono hD s x₀ (pt i)) = 0 := by
        intro i
        rw [hYN, p1nstNorm, p1nst_U_marked s h q₀.down ha0 i, ← hev i, p1MobInv_eval,
          ncM_exInv_self]
      have hmemH0 : p1nsF hAs GB δs h0s hmonos g (X x₀) ∈ p1H0Sub hAs δs h0s hmonos :=
        (mem_p1H0Sub_iff hAs δs h0s hmonos hξc hrepF).2 hvan
      have hFtx : Ft x₀ = ⟨_, hmemH0⟩ := p1H0Proj_of_mem hAs δs h0s hmonos ⟨_, hmemH0⟩
      have hsecx : p1H0Sec hAs δs h0s hmonos (Ft x₀).1 =
          fun y : sphere3.S => ncM_exInv y (p1nsYx c hA δ h0 hmono hD s x₀ y) := by
        rw [hFtx]
        exact p1H0Sec_eq hAs δs h0s hmonos hξc hrepF
      refine (p1nst_mem_V_iff s h hS h1 hN hr' hrR' h₂ q₀).2 ⟨ha0, p₀, Ft x₀, hF, hev, fun y => ?_⟩
      rw [hsecx, ← hYN y]
      exact ncM_ex_exInv (hhemi y)
    · -- `|F| > R` near `q₀`
      have hc : ContinuousAt (fun q : (ΦN).O => Ft q.down.1) q₀ :=
        ContinuousAt.comp (g := Ft) (hFtc.continuousAt (hdo.mem_nhds hx₀d)) hπ.continuousAt
      have ev3 : ∀ᶠ q : (ΦN).O in 𝓝 q₀, R < ‖Ft q.down.1‖ :=
        continuousAt_const.eventually_lt hc.norm (by linarith [not_lt.1 hF])
      filter_upwards [ev1, ev2, ev3] with q hq1 hq2 hq3 z _ hzR
      refine ⟨fun f => ?_⟩
      obtain ⟨hqV, hτ⟩ := hiso q z ⟨f⟩
      obtain ⟨hXl, hX1, hX2, -⟩ := hXp q.down.1 hq1
      have hρ1 : (ρb : (Fin 8 → ℝ) → ℝ) (p1nsLamL hA δ h0 hmono hD s q.down.1) = 1 :=
        ρb.one_of_mem_closedBall (Metric.mem_closedBall.2 (Metric.mem_ball.1 hq2).le)
      have e := p1ns_F_eq_xi s h hS h1 hN hr' hrR' h₂ GB hρ hρs hm' (by linarith) hqV hXl hX1
        hX2 hρ1
      have hFq : Ft q.down.1 = p1ssXi hAs δs h0s hmonos (p1nstTau (ΦN) (Φs) q) := by
        change p1H0Proj hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos g (X q.down.1)) = _
        rw [e]
        exact p1H0Proj_of_mem hAs δs h0s hmonos _
      rw [hFq, hτ] at hq3
      linarith
  · -- an inner product `< 2m` at `q₀` stays `< 2m` near `q₀`
    push Not at hmar
    obtain ⟨y₀, hy₀⟩ := hmar
    set k₀ : ℂ × p1Conf3 × S2 × E3 × E2 := (x₀.1, p₀, y₀,
      p1nsAq hA δ h0 hmono hD s x₀ y₀, p1nsZq hA δ h0 hmono hD s x₀ y₀) with hk₀def
    have hcIP : ContinuousAt (p1nsIP s c) k₀ :=
      continuousAt_p1nsIP s c ha₀ (p1nsKE_x_ne_zero s ha₀ y₀)
    obtain ⟨δu, hδu, hδ⟩ := Metric.continuousAt_iff.1 hcIP (2 * p1nsMg As r' - p1nsIP s c k₀)
      (by linarith)
    have hA₀c := p1ns_continuous_Aq hA δ h0 hmono hD s x₀
    have hZ₀c := p1ns_continuous_Zq hA δ h0 hmono hD s x₀ ha₀
    set C : ℝ := (‖p1nsP32‖ + 1) * (ncLocK E3 + 1) with hCdef
    have hK0 : 0 ≤ ncLocK E3 := ncLocK_nonneg
    have hC : 0 < C := by positivity
    have hKC : ncLocK E3 ≤ C := by
      rw [hCdef]
      nlinarith [norm_nonneg p1nsP32]
    have hPKC : ‖p1nsP32‖ * ncLocK E3 ≤ C := by
      rw [hCdef]
      nlinarith [norm_nonneg p1nsP32]
    have ev4 : ∀ᶠ q : (ΦN).O in 𝓝 q₀, q.down.1.1 ∈ Metric.ball x₀.1 δu :=
      (continuous_fst.comp hπ).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hδu)
    have ev5 : ∀ᶠ q : (ΦN).O in 𝓝 q₀,
        p1nsConf s c (p1nstEvLin hA δ h0 hmono hD s q.down.1) ∈ Metric.ball p₀ δu := by
      have hc : ContinuousAt (fun q : (ΦN).O =>
          p1nsConf s c (p1nstEvLin hA δ h0 hmono hD s q.down.1)) q₀ :=
        ContinuousAt.comp (g := p1nsConf s c) (contMDiffAt_p1nsConf s c hw₀).continuousAt
          ((p1nstEvLin hA δ h0 hmono hD s).continuous.comp hπ).continuousAt
      exact hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hδu)
    have ev6 : ∀ᶠ q : (ΦN).O in 𝓝 q₀, X q.down.1 ∈ Metric.ball (X x₀) (δu / C) := by
      have hc : ContinuousAt (fun q : (ΦN).O => X q.down.1) q₀ :=
        ContinuousAt.comp (g := X) (hXc.continuousAt (hdo.mem_nhds hx₀d)) hπ.continuousAt
      exact hc.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [ev1, ev4, ev5, ev6] with q hq1 hq4 hq5 hq6 z _ _
    refine ⟨fun f => ?_⟩
    obtain ⟨hqV, -⟩ := hiso q z ⟨f⟩
    set x := q.down.1 with hxdef
    have hΛ : x.1 ∈ t4kΛ := hBΛ hq1
    obtain ⟨hXl, hX1, hX2, -⟩ := hXp x hq1
    have hΔ : ‖X x₀ - X x‖ < δu / C := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact Metric.mem_ball.1 hq6
    have hAc := p1ns_continuous_Aq hA δ h0 hmono hD s x
    have hZc := p1ns_continuous_Zq hA δ h0 hmono hD s x hΛ
    have hCΔ : C * ‖X x₀ - X x‖ < δu := by
      rw [lt_div_iff₀ hC] at hΔ
      linarith
    have hAcl : ‖p1nsAq hA δ h0 hmono hD s x₀ y₀ - p1nsAq hA δ h0 hmono hD s x y₀‖ < δu := by
      have e1 := p1ns_cst_sup_sub hA₀c hAc hX1₀ hX1 y₀
      have e2 : ‖(X x₀).2.1 - (X x).2.1‖ ≤ ‖X x₀ - X x‖ :=
        (norm_fst_le (X x₀ - X x).2).trans (norm_snd_le (X x₀ - X x))
      calc _ ≤ ncLocK E3 * ‖(X x₀).2.1 - (X x).2.1‖ := e1
        _ ≤ C * ‖X x₀ - X x‖ :=
            mul_le_mul hKC e2 (norm_nonneg _) hC.le
        _ < δu := hCΔ
    have hZcl : ‖p1nsZq hA δ h0 hmono hD s x₀ y₀ - p1nsZq hA δ h0 hmono hD s x y₀‖ < δu := by
      have e1 := p1ns_cst_sup_sub (p1nsI23.continuous.comp hZ₀c) (p1nsI23.continuous.comp hZc)
        hX2₀ hX2 y₀
      have e2 : ‖(X x₀).2.2.1 - (X x).2.2.1‖ ≤ ‖X x₀ - X x‖ :=
        ((norm_fst_le (X x₀ - X x).2.2).trans (norm_snd_le (X x₀ - X x).2)).trans
          (norm_snd_le (X x₀ - X x))
      calc _ ≤ ‖p1nsP32‖ * ‖p1nsI23 (p1nsZq hA δ h0 hmono hD s x₀ y₀) -
            p1nsI23 (p1nsZq hA δ h0 hmono hD s x y₀)‖ := p1ns_norm_sub_le_I23 _ _
        _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖(X x₀).2.2.1 - (X x).2.2.1‖) :=
            mul_le_mul_of_nonneg_left e1 (norm_nonneg _)
        _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖X x₀ - X x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hK0) (norm_nonneg _)
        _ = (‖p1nsP32‖ * ncLocK E3) * ‖X x₀ - X x‖ := by ring
        _ ≤ C * ‖X x₀ - X x‖ := mul_le_mul_of_nonneg_right hPKC (norm_nonneg _)
        _ < δu := hCΔ
    have hdist : dist (x.1, p1nsConf s c (p1nstEvLin hA δ h0 hmono hD s x), y₀,
        p1nsAq hA δ h0 hmono hD s x y₀, p1nsZq hA δ h0 hmono hD s x y₀) k₀ < δu := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      refine max_lt ?_ (max_lt ?_ (max_lt ?_ (max_lt ?_ ?_)))
      · exact Metric.mem_ball.1 hq4
      · exact Metric.mem_ball.1 hq5
      · change dist y₀ y₀ < δu
        rw [dist_self]; exact hδu
      · rw [dist_eq_norm, norm_sub_rev]; exact hAcl
      · rw [dist_eq_norm, norm_sub_rev]; exact hZcl
    have hu := hδ hdist
    rw [Real.dist_eq] at hu
    have hlt := (abs_lt.1 hu).2
    have hm := p1propG_mar s h hS h1 hN hr' hrR' h₂ hqV y₀
    linarith

end GlN

/-! ## 2. The charts at `D₁₂₃` off the overlap at `a ≠ 0` -/

section GlT

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} {hβ : IsCutoff stdCutoff}
  {l : ℂ} {Λ₀ : Set ℂ} {hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}} {κ₀ : ℂ} {c : p1Conf3} {r ρ : ℝ}
  {hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r}
  {hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r}
  {hE : P1TripObjE0 C} {h1 : ∀ j, (ntA2 C).s0 j = 1} {hΛo : IsOpen Λ₀} {hκ : κ₀ ∈ Λ₀}
  {hρ : 0 < ρ}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hT : p1t1Ob C hle hβ hΛ κ₀ ρ hR ⊆ ⋃ i, Ob i}
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦT" => p1tstT C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **Off the overlap at `a ≠ 0`, for a chart at `D₁₂₃`**: for `R < r'` and a closed ball
`B̄(o₁, ρ')` of `(S²)³` inside `Conf₃`, every point `q₀ ∉ V` of `T` with `a ≠ 0` has a
neighbourhood whose objects are isomorphic to no object `Ψ_sm(p, ξ)` with `d(p, o₁) < ρ'` and
`|ξ| < R` (as `p1propG_closed`, with the inputs of `GWMemoir.P1TSmTo12`). -/
theorem p1propGT_closed (o₁ : S2 × S2 × S2) {ρ' R : ℝ}
    (hρc : ∀ t : S2 × S2 × S2, dist t o₁ ≤ ρ' → t ∈ p1Conf3) (hRr : R < r')
    {q₀ : (ΦT).O} (ha0 : q₀.down.1.1.2 p1nbJ ≠ 0) (hq₀ : q₀ ∉ p1nstV ΦT Φs) :
    ∀ᶠ q in 𝓝 q₀, ∀ z : (Φs).O, dist (z.1 : S2 × S2 × S2) o₁ < ρ' →
      ‖p1ssXi hAs δs h0s hmonos z‖ < R →
        IsEmpty (StableMap.Iso ((ΦT).obj q).1 ((Φs).obj z).1) := by
  have hπ : Continuous fun q : (ΦT).O =>
      (q.down.1 : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  have hiso : ∀ (q : (ΦT).O) (z : (Φs).O),
      Nonempty (StableMap.Iso ((ΦT).obj q).1 ((Φs).obj z).1) →
        q ∈ p1nstV ΦT Φs ∧ p1nstTau ΦT Φs q = z := fun q z ⟨f⟩ =>
    ⟨⟨z, ⟨f⟩⟩, (p1nstTau_eq_of_iso f).symm⟩
  have hTri : ∀ q ∈ p1nstV ΦT Φs, p1tsTri c (p1tstMk C l κ₀ q.down.1) =
      ((p1nstTau ΦT Φs q).1 : S2 × S2 × S2) := fun q hq => by
    have hτ := (p1tst_tau_fst hr' hrR' h₂ hq).trans (p1tst_ev_eq C hle l κ₀ c q.down.1)
    rw [p1tsTri, ← hτ]
    rfl
  have ha₀ : q₀.down.1.1.2 p1nbJ ∈ t4kΛ := ⟨ha0, p1to_half (p1tstX q₀)⟩
  have hκ₁ : P1TripLam l (κ₀ + q₀.down.1.1.1) := p1tstK_lam q₀
  set U₀ := ppDom (Fin sphTree2.k → ℂ) (ntEuSc C) ρ {x | ‖x‖ < r} with hU₀def
  have hU₀ : IsOpen U₀ := isOpen_ppDom (isOpen_lt continuous_norm continuous_const)
  obtain ⟨B, hBo, h₀B, hBΛ, X, hXs, hXp⟩ :=
    p1ts_exists_inputs C hle h1 As δs h0s hmonos l hΛo hΛ κ₀ hU₀ ha₀ hκ₁
  set z₀ := q₀.down.1 with hz₀def
  set w₀ := p1tstMk C l κ₀ z₀ with hw₀def
  set DX := p1tsXDom C Λ₀ κ₀ U₀ B with hDXdef
  have hdo : IsOpen DX := isOpen_p1tsXDom C hΛo κ₀ hU₀ hBo
  have hDXsub : DX ⊆ p1trcDom Λ₀ κ₀ U₀ := inter_subset_left
  have hlc := (continuousOn_p1tsLam C l hΛo hΛ κ₀ hU₀).mono hDXsub
  have hmc := (continuousOn_p1tstMk C l hΛo hΛ κ₀ hU₀).mono hDXsub
  have hz₀D : z₀ ∈ DX := ⟨p1t1O_sub_cr C hβ le_rfl le_rfl q₀.down.2, h₀B⟩
  have hc0 : ContinuousAt (fun q : (ΦT).O => p1tstMk C l κ₀ q.down.1) q₀ :=
    ContinuousAt.comp (g := p1tstMk C l κ₀) (hmc.continuousAt (hdo.mem_nhds hz₀D))
      hπ.continuousAt
  by_cases hTd : dist (p1tsTri c w₀) o₁ ≤ ρ'
  swap
  · -- the triple of values is far from `o₁`
    have hc : ContinuousAt (fun q : (ΦT).O => p1tsTri c (p1tstMk C l κ₀ q.down.1)) q₀ :=
      (continuous_p1tsTri c).continuousAt.comp hc0
    filter_upwards [continuousAt_const.eventually_lt (hc.dist continuousAt_const)
      (not_le.1 hTd)] with q hq z hz _
    refine ⟨fun f => ?_⟩
    obtain ⟨hqV, hτ⟩ := hiso q z ⟨f⟩
    have e := hTri q hqV
    rw [hτ] at e
    change ρ' < dist (p1tsTri c (p1tstMk C l κ₀ q.down.1)) o₁ at hq
    rw [e] at hq
    linarith
  have hw₀ : p1tsTri c w₀ ∈ p1Conf3 := hρc _ hTd
  set l₀ := p1tsLam C l κ₀ z₀ with hl₀def
  have hl₀ : l₀ ∈ p1tsLamU l κ₀ c := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hl₀def, p1tsEnc_symm_lam]; exact ha₀
    · rw [hl₀def, p1tsEnc_symm_lam]; exact hκ₁
    · rw [hl₀def, p1tsEnc_symm_lam]; exact hw₀
  obtain ⟨R₁, hR₁, hR₁s⟩ := Metric.isOpen_iff.1 (isOpen_p1tsLamU l κ₀ c) l₀ hl₀
  let ρb : ContDiffBump l₀ := ⟨R₁ / 4, R₁ / 2, by positivity, by linarith⟩
  have hρb : ContDiff ℝ ∞ (ρb : (Fin 10 → ℝ) → ℝ) := ρb.contDiff (n := ⊤)
  have hρs : tsupport (ρb : (Fin 10 → ℝ) → ℝ) ⊆ p1tsLamU l κ₀ c := by
    rw [ρb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change R₁ / 2 < R₁; linarith)).trans hR₁s
  have hM : 0 < p1nsMg As r' := p1nsMg_pos As hr'
  have hm' : 0 < p1nsMg As r' / 2 := by positivity
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  set g := p1tsCoefG l κ₀ c As hρb hρs hm'
  set Ft : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0 → (p1H0 hAs δs h0s hmonos) 0 :=
    fun x => p1H0Proj hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos g (X x)) with hFtdef
  have hd := isScDomain_p1tsXDom C hΛo κ₀ hU₀ hBo
  have hFt : IsScSmooth DX Ft :=
    ((p1H0Proj hAs δs h0s hmonos).isScSmooth (isScDomain_univ _)).comp hd (isScDomain_univ _)
      ((p1nsF_isScSmooth hAs GB δs h0s hmonos g isOpen_univ).comp hd (isScDomain_univ _) hXs
        (mapsTo_univ _ _)) (mapsTo_univ _ _)
  have hFtc : ContinuousOn Ft DX := (hFt 0).continuousOn_base
  have hXc : ContinuousOn X DX := (hXs 0).continuousOn_base
  obtain ⟨hXl₀, hX1₀, hX2₀, -⟩ := hXp z₀ hz₀D
  have hρ1₀ : (ρb : (Fin 10 → ℝ) → ℝ) l₀ = 1 :=
    ρb.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  set a₀ := z₀.1.2 p1nbJ with ha₀def
  set κ₁ := κ₀ + z₀.1.1 with hκ₁def
  set p₀ := p1tsConf c w₀ with hp₀def
  have hca : ContinuousAt (fun q : (ΦT).O => (p1tsPar C q.down.1)) q₀ :=
    ((p1tsPar C).continuous.comp hπ).continuousAt
  have ev1 : ∀ᶠ q : (ΦT).O in 𝓝 q₀, q.down.1 ∈ DX :=
    hπ.continuousAt.preimage_mem_nhds (hdo.mem_nhds hz₀D)
  have ev2 : ∀ᶠ q : (ΦT).O in 𝓝 q₀, p1tsLam C l κ₀ q.down.1 ∈ Metric.ball l₀ (R₁ / 4) := by
    have hc : ContinuousAt (fun q : (ΦT).O => p1tsLam C l κ₀ q.down.1) q₀ :=
      ContinuousAt.comp (g := p1tsLam C l κ₀) (hlc.continuousAt (hdo.mem_nhds hz₀D))
        hπ.continuousAt
    exact hc.preimage_mem_nhds (Metric.ball_mem_nhds l₀ (by positivity))
  by_cases hmar : ∀ y : S2, 2 * p1nsMg As r' ≤ p1tsIP l c (a₀, κ₁, p₀, y,
      p1tsAz C hle l κ₀ z₀ y, p1tsZz C hle l κ₀ z₀ y)
  · by_cases hF : ‖Ft z₀‖ < r'
    · -- `q₀` would lie in the overlap
      exfalso
      apply hq₀
      have hqa0 : (p1tstX q₀).1.1 ≠ 0 := ha0
      have hmar' : ∀ y : S2, 2 * (p1nsMg As r' / 2) ≤
          inner ℝ (y : E3) ((p1tsYz C hle l κ₀ c z₀ y : S2) : E3) := by
        intro y
        have hy := hmar y
        change 2 * (p1nsMg As r' / 2) ≤ p1tsIP l c (a₀, κ₁, p₀, y,
          p1tsAz C hle l κ₀ z₀ y, p1tsZz C hle l κ₀ z₀ y)
        linarith
      have hhemi : ∀ y : S2, p1tsYz C hle l κ₀ c z₀ y ∈ ncM_hemi y := fun y =>
        lt_of_lt_of_le (by positivity) (hmar' y)
      have hrep := p1ts_SB_isRep C hle l κ₀ c GB hρb hρs hm' ha₀ hXl₀ hX1₀ hX2₀ hρ1₀ hmar'
      have hξc := p1ns_isContSection_exInv (p1ts_continuous_Yz C hle l κ₀ c ha₀ hκ₁) hhemi
      have hsec : p1nsSB GB δs h0s hmonos g 0 (X z₀) ∈ sectionSpace As δs h0s hmonos :=
        Submodule.le_topologicalClosure _ ⟨_, hξc, fun a b hab => by
          rw [show sphere3.nodes = ∅ from rfl] at hab; exact hab.elim, hrep⟩
      have hF1 := p1nsF_coe_of_mem hAs GB δs h0s hmonos g hsec
      have hrepF : IsRep (fun y : sphere3.S => ncM_exInv y (p1tsYz C hle l κ₀ c z₀ y))
          (p1nsF hAs GB δs h0s hmonos g (X z₀)).1 := by
        rw [hF1]; exact hrep
      have hYN : ∀ y : S2, p1tsYz C hle l κ₀ c z₀ y =
          p1tstNorm c stdCutoff (p1tstK_lam q₀) (p1tstX q₀) hqa0 p₀ y := by
        intro y
        rw [p1tstNorm_eq_KE q₀ hqa0 p₀ (fun y hy => p1nsZeta_neck _ hy) (fun z => rfl)
          (fun y hy => p1nsAf_far _ hy) y]
        unfold p1tsYz p1tsYS
        rw [← p1tsTh_eq_f l ha₀]
        rfl
      have hev : ∀ i, p1Pt p₀ i = p1tstEv (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) l
          (p1tstK q₀) c (p1tstX q₀).1.2 i := fun i =>
        congrFun ((p1Pt_p1tsConf c hw₀).trans (p1tst_ev_eq C hle l κ₀ c z₀).symm) i
      have hvan : ∀ i, ncM_exInv (pt i) (p1tsYz C hle l κ₀ c z₀ (pt i)) = 0 := by
        intro i
        rw [hYN, p1tstNorm, p1tst_U_marked (p1tstK_lam q₀) hR (p1tstX q₀) hqa0 i, ← hev i,
          p1MobInv_eval, ncM_exInv_self]
      have hmemH0 : p1nsF hAs GB δs h0s hmonos g (X z₀) ∈ p1H0Sub hAs δs h0s hmonos :=
        (mem_p1H0Sub_iff hAs δs h0s hmonos hξc hrepF).2 hvan
      have hFtx : Ft z₀ = ⟨_, hmemH0⟩ := p1H0Proj_of_mem hAs δs h0s hmonos ⟨_, hmemH0⟩
      have hsecx : p1H0Sec hAs δs h0s hmonos (Ft z₀).1 =
          fun y : sphere3.S => ncM_exInv y (p1tsYz C hle l κ₀ c z₀ y) := by
        rw [hFtx]
        exact p1H0Sec_eq hAs δs h0s hmonos hξc hrepF
      refine (p1tst_mem_V_iff hr' hrR' h₂ q₀).2 ⟨hqa0, p₀, Ft z₀, hF, hev, fun y => ?_⟩
      rw [hsecx, ← hYN y]
      exact ncM_ex_exInv (hhemi y)
    · -- `|F| > R` near `q₀`
      have hc : ContinuousAt (fun q : (ΦT).O => Ft q.down.1) q₀ :=
        ContinuousAt.comp (g := Ft) (hFtc.continuousAt (hdo.mem_nhds hz₀D)) hπ.continuousAt
      have ev3 : ∀ᶠ q : (ΦT).O in 𝓝 q₀, R < ‖Ft q.down.1‖ :=
        continuousAt_const.eventually_lt hc.norm (by linarith [not_lt.1 hF])
      filter_upwards [ev1, ev2, ev3] with q hq1 hq2 hq3 z _ hzR
      refine ⟨fun f => ?_⟩
      obtain ⟨hqV, hτ⟩ := hiso q z ⟨f⟩
      obtain ⟨hXl, hX1, hX2, -⟩ := hXp q.down.1 hq1
      have hρ1 : (ρb : (Fin 10 → ℝ) → ℝ) (p1tsLam C l κ₀ q.down.1) = 1 :=
        ρb.one_of_mem_closedBall (Metric.mem_closedBall.2 (Metric.mem_ball.1 hq2).le)
      have e := p1ts_F_eq_xi hr' hrR' h₂ GB hρb hρs hm' (by linarith) hqV hXl hX1 hX2 hρ1
      have hFq : Ft q.down.1 = p1ssXi hAs δs h0s hmonos (p1nstTau ΦT Φs q) := by
        change p1H0Proj hAs δs h0s hmonos 0 (p1nsF hAs GB δs h0s hmonos g (X q.down.1)) = _
        rw [e]
        exact p1H0Proj_of_mem hAs δs h0s hmonos _
      rw [hFq, hτ] at hq3
      linarith
  · -- an inner product `< 2m` at `q₀` stays `< 2m` near `q₀`
    push Not at hmar
    obtain ⟨y₀, hy₀⟩ := hmar
    set k₀ : ℂ × ℂ × p1Conf3 × S2 × E3 × E2 := (a₀, κ₁, p₀, y₀,
      p1tsAz C hle l κ₀ z₀ y₀, p1tsZz C hle l κ₀ z₀ y₀) with hk₀def
    have hcIP : ContinuousAt (p1tsIP l c) k₀ :=
      continuousAt_p1tsIP l c ha₀ hκ₁ (p1tsKE_z_ne_zero C hle l κ₀ ha₀ y₀)
    obtain ⟨δu, hδu, hδ⟩ := Metric.continuousAt_iff.1 hcIP (2 * p1nsMg As r' - p1tsIP l c k₀)
      (by linarith)
    have hA₀c := p1ts_continuous_Az C hle l κ₀ z₀
    have hZ₀c := p1ts_continuous_Zz C hle l κ₀ z₀ ha₀
    set Cc : ℝ := (‖p1nsP32‖ + 1) * (ncLocK E3 + 1) with hCdef
    have hK0 : 0 ≤ ncLocK E3 := ncLocK_nonneg
    have hC : 0 < Cc := by positivity
    have hKC : ncLocK E3 ≤ Cc := by
      rw [hCdef]
      nlinarith [norm_nonneg p1nsP32]
    have hPKC : ‖p1nsP32‖ * ncLocK E3 ≤ Cc := by
      rw [hCdef]
      nlinarith [norm_nonneg p1nsP32]
    have ev4 : ∀ᶠ q : (ΦT).O in 𝓝 q₀, q.down.1.1.2 p1nbJ ∈ Metric.ball a₀ δu := by
      have hc : ContinuousAt (fun q : (ΦT).O => q.down.1.1.2 p1nbJ) q₀ :=
        continuous_fst.continuousAt.comp hca
      exact hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hδu)
    have ev4' : ∀ᶠ q : (ΦT).O in 𝓝 q₀, κ₀ + q.down.1.1.1 ∈ Metric.ball κ₁ δu := by
      have hc : ContinuousAt (fun q : (ΦT).O => κ₀ + q.down.1.1.1) q₀ :=
        continuousAt_const.add (continuous_snd.continuousAt.comp hca)
      exact hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hδu)
    have ev5 : ∀ᶠ q : (ΦT).O in 𝓝 q₀,
        p1tsConf c (p1tstMk C l κ₀ q.down.1) ∈ Metric.ball p₀ δu := by
      have hc : ContinuousAt (fun q : (ΦT).O => p1tsConf c (p1tstMk C l κ₀ q.down.1)) q₀ :=
        ContinuousAt.comp (g := p1tsConf c) (contMDiffAt_p1tsConf c hw₀).continuousAt hc0
      exact hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hδu)
    have ev6 : ∀ᶠ q : (ΦT).O in 𝓝 q₀, X q.down.1 ∈ Metric.ball (X z₀) (δu / Cc) := by
      have hc : ContinuousAt (fun q : (ΦT).O => X q.down.1) q₀ :=
        ContinuousAt.comp (g := X) (hXc.continuousAt (hdo.mem_nhds hz₀D)) hπ.continuousAt
      exact hc.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
    filter_upwards [ev1, ev4, ev4', ev5, ev6] with q hq1 hq4 hq4' hq5 hq6 z _ _
    refine ⟨fun f => ?_⟩
    obtain ⟨hqV, -⟩ := hiso q z ⟨f⟩
    set x := q.down.1 with hxdef
    have hB : (x.1.2 p1nbJ, κ₀ + x.1.1) ∈ t4kΛ ×ˢ {κ | P1TripLam l κ} := hBΛ hq1.2
    have hΛ' : x.1.2 p1nbJ ∈ t4kΛ := hB.1
    obtain ⟨hXl, hX1, hX2, -⟩ := hXp x hq1
    have hΔ : ‖X z₀ - X x‖ < δu / Cc := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact Metric.mem_ball.1 hq6
    have hAc := p1ts_continuous_Az C hle l κ₀ x
    have hZc := p1ts_continuous_Zz C hle l κ₀ x hΛ'
    have hCΔ : Cc * ‖X z₀ - X x‖ < δu := by
      rw [lt_div_iff₀ hC] at hΔ
      linarith
    have hAcl : ‖p1tsAz C hle l κ₀ z₀ y₀ - p1tsAz C hle l κ₀ x y₀‖ < δu := by
      have e1 := p1ns_cst_sup_sub hA₀c hAc hX1₀ hX1 y₀
      have e2 : ‖(X z₀).2.1 - (X x).2.1‖ ≤ ‖X z₀ - X x‖ :=
        (norm_fst_le (X z₀ - X x).2).trans (norm_snd_le (X z₀ - X x))
      calc _ ≤ ncLocK E3 * ‖(X z₀).2.1 - (X x).2.1‖ := e1
        _ ≤ Cc * ‖X z₀ - X x‖ := mul_le_mul hKC e2 (norm_nonneg _) hC.le
        _ < δu := hCΔ
    have hZcl : ‖p1tsZz C hle l κ₀ z₀ y₀ - p1tsZz C hle l κ₀ x y₀‖ < δu := by
      have e1 := p1ns_cst_sup_sub (p1nsI23.continuous.comp hZ₀c) (p1nsI23.continuous.comp hZc)
        hX2₀ hX2 y₀
      have e2 : ‖(X z₀).2.2.1 - (X x).2.2.1‖ ≤ ‖X z₀ - X x‖ :=
        ((norm_fst_le (X z₀ - X x).2.2).trans (norm_snd_le (X z₀ - X x).2)).trans
          (norm_snd_le (X z₀ - X x))
      calc _ ≤ ‖p1nsP32‖ * ‖p1nsI23 (p1tsZz C hle l κ₀ z₀ y₀) -
            p1nsI23 (p1tsZz C hle l κ₀ x y₀)‖ := p1ns_norm_sub_le_I23 _ _
        _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖(X z₀).2.2.1 - (X x).2.2.1‖) :=
            mul_le_mul_of_nonneg_left e1 (norm_nonneg _)
        _ ≤ ‖p1nsP32‖ * (ncLocK E3 * ‖X z₀ - X x‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 hK0) (norm_nonneg _)
        _ = (‖p1nsP32‖ * ncLocK E3) * ‖X z₀ - X x‖ := by ring
        _ ≤ Cc * ‖X z₀ - X x‖ := mul_le_mul_of_nonneg_right hPKC (norm_nonneg _)
        _ < δu := hCΔ
    have hdist : dist (x.1.2 p1nbJ, κ₀ + x.1.1, p1tsConf c (p1tstMk C l κ₀ x), y₀,
        p1tsAz C hle l κ₀ x y₀, p1tsZz C hle l κ₀ x y₀) k₀ < δu := by
      rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
      refine max_lt ?_ (max_lt ?_ (max_lt ?_ (max_lt ?_ (max_lt ?_ ?_))))
      · exact Metric.mem_ball.1 hq4
      · exact Metric.mem_ball.1 hq4'
      · exact Metric.mem_ball.1 hq5
      · change dist y₀ y₀ < δu
        rw [dist_self]; exact hδu
      · rw [dist_eq_norm, norm_sub_rev]; exact hAcl
      · rw [dist_eq_norm, norm_sub_rev]; exact hZcl
    have hu := hδ hdist
    rw [Real.dist_eq] at hu
    have hlt := (abs_lt.1 hu).2
    have hm : 2 * p1nsMg As r' ≤ p1tsIP l c (x.1.2 p1nbJ, κ₀ + x.1.1,
        p1tsConf c (p1tstMk C l κ₀ x), y₀, p1tsAz C hle l κ₀ x y₀, p1tsZz C hle l κ₀ x y₀) :=
      p1ts_mar_tau hr' hrR' h₂ hqV y₀
    linarith

end GlT

/-! ## 3. For the family -/

section Family

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **A closed ball around a point of `Conf₃` inside `Conf₃`.** -/
lemma p1prop_conf_ball (o : p1Conf3) :
    ∃ ρ > 0, ∀ t : S2 × S2 × S2, dist t (o : S2 × S2 × S2) ≤ ρ → t ∈ p1Conf3 := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 p1Conf3.isOpen (o : S2 × S2 × S2) o.2
  exact ⟨ε / 2, half_pos hε, fun t ht => hb (Metric.mem_ball.2 (by linarith))⟩

/-- The neighbourhood `{d(p, o₁) < ρ, |ξ| < R}` of a point `o` of the smooth chart, with
`R = (|ξ_o| + r')/2`. -/
lemma p1prop_sm_nbhd (o : (p1g2Psi D .sm).O) {ρ : ℝ} (hρ : 0 < ρ) :
    IsOpen {p : (p1g2Psi D .sm).O | dist (p.1 : S2 × S2 × S2) (o.1 : S2 × S2 × S2) < ρ ∧
      ‖p.2.down.1‖ < (‖o.2.down.1‖ + D.rSm) / 2} ∧
    o ∈ {p : (p1g2Psi D .sm).O | dist (p.1 : S2 × S2 × S2) (o.1 : S2 × S2 × S2) < ρ ∧
      ‖p.2.down.1‖ < (‖o.2.down.1‖ + D.rSm) / 2} ∧
    (‖o.2.down.1‖ + D.rSm) / 2 < D.rSm := by
  have ho : ‖o.2.down.1‖ < D.rSm := mem_ball_zero_iff.1 o.2.down.2
  refine ⟨?_, ⟨?_, ?_⟩, by linarith⟩
  · exact (isOpen_lt ((continuous_subtype_val.comp continuous_fst).dist continuous_const)
      continuous_const).inter (isOpen_lt (p1prop_continuous_xi D).norm continuous_const)
  · rw [dist_self]; exact hρ
  · linarith

/-- **`P1G2EndsGl` holds at every point of the smooth chart** (`p1propG_closed`). -/
theorem p1prop_endsGl (s : Fin 3) (j : Fin nN) (o : (p1g2Psi D .sm).O) :
    P1G2EndsGl D s j o := by
  obtain ⟨ρ, hρ, hρc⟩ := p1prop_conf_ball o.1
  obtain ⟨hUo, hoU, hR⟩ := p1prop_sm_nbhd D o hρ
  refine ⟨_, hUo, hoU, fun q ha0 hq => ?_⟩
  have H := p1propG_closed (hG := D.hG) (hσ := D.hσ) (hδ0 := D.CT.hδ0)
    (hβ := isCutoff_stdCutoff) (haut := p1g2_haut D) (hAs := D.hAs) s (D.hRN s j) (D.hSN s j)
    D.h1 (p1g2Sub D (.N s j)) D.rSm_pos D.rSm_le (p1g2Sub D .sm) (o.1 : S2 × S2 × S2) hρc hR
    ha0 hq
  filter_upwards [H] with q' hq' p hp
  exact ⟨fun f => (hq' p hp.1 hp.2).false f.symm⟩

/-- **`P1G2EndsGlT` holds at every point of the smooth chart** (`p1propGT_closed`). -/
theorem p1prop_endsGlT (j : Fin nT) (o : (p1g2Psi D .sm).O) : P1G2EndsGlT D j o := by
  obtain ⟨ρ, hρ, hρc⟩ := p1prop_conf_ball o.1
  obtain ⟨hUo, hoU, hR⟩ := p1prop_sm_nbhd D o hρ
  refine ⟨_, hUo, hoU, fun q ha0 hq => ?_⟩
  have H := p1propGT_closed (C := D.CT) (hle := D.hle) (hβ := isCutoff_stdCutoff)
    (hΛ := D.hΛT j) (hR := D.hRT j) (hS := D.hST j) (hE := D.hE) (h1 := D.hT1)
    (hΛo := D.hΛo j) (hκ := D.hκT j) (hρ := D.hρT j) (hT := p1g2Sub D (.T j))
    (haut := p1g2_haut D) (hAs := D.hAs) D.rSm_pos D.rSm_le (p1g2Sub D .sm)
    (o.1 : S2 × S2 × S2) hρc hR ha0 hq
  filter_upwards [H] with q' hq' p hp
  exact ⟨fun f => (hq' p hp.1 hp.2).false f.symm⟩

/-- **The field `ends` of `P1G2Proper` at the charts `T_j`**, at every point of the smooth
chart, with no input. -/
theorem p1prop_ends_T_all (j : Fin nT) (o : (p1g2Psi D .sm).O) :
    ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D (.T j)) U :=
  p1prop_ends_T D j o (p1prop_endsGlT D j o)

/-- **The field `ends` of `P1G2Proper` at the ghost-bubble charts `N_{s,j}`**, at every point `o`
of the smooth chart with `o_m ≠ c₁` or `d(c₁, c₀) > εN` (`m` the main label, `c = cN s j`). -/
theorem p1prop_ends_N_all (s : Fin 3) (j : Fin nN) (o : (p1g2Psi D .sm).O)
    (ho : p1Pt o.1 (p1NMain s) = p1Pt (D.cN s j) 1 →
      D.εN < dist (p1Pt (D.cN s j) 1) (p1Pt (D.cN s j) 0)) :
    ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D (.N s j)) U :=
  p1prop_ends_N' D s j o ho (p1prop_endsGl D s j o)

end Family

end GWMemoir
