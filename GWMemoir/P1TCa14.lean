import GWMemoir.P1TCa13
import GWMemoir.P1CCa21
import GWMemoir.P1TTa10

/-!
# The two kinds of charts as sources and targets of the lift

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 and
Proposition 3.39 (pp. 73, 94), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* **`p1tc1_src_C`**, **`p1tc1_src_T`**: near a point with one node the data `(a, x, w)` of the
  source family, for a corner chart with `a₂ ≠ 0` (`a = a₁`, `x = p1tcGs a₂ η`, `w` the ghost
  marks for `c(a₂)`) and for a chart at `D₁₂₃` (`w` the ghost marks for `κ`);
* **`p1tc1_tgt_C`**, **`p1tc1_tgt_T`**: a lift `(P, K, X)` gives an sc-smooth map into the set of
  the chart: `(a₁′, a₂′, ξ′)` with `c(a₂′) = K`, `p1tcGs a₂′ ξ′ = X`, and `(κ′, a′, X)` with
  `κ′ = K`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. Corner charts -/

section Corner

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1)

set_option quotPrecheck false in
local notation "DC" => parDom (ℂ × ℂ) (ntEuSc C)

include hs1 in
/-- The numbers `c(a)` are small for the gluing parameters of the chart. -/
lemma p1tc1_cZ_small {a : ℂ} (ha0 : a ≠ 0) (h : ‖a‖ < ntSpA1 C) : ‖sdnl_cZ a‖ < sdnl_η := by
  have h1 : 2 ≤ ntSpSig C := by
    have j := ntNodeX C.A p1ccrMG
    have h2 : |C.A.s0 j| ≤ ∑ j, |C.A.s0 j| :=
      Finset.single_le_sum (f := fun j => |C.A.s0 j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    rw [hs1 j, abs_one] at h2
    have h3 := abs_nonneg (ntSpFar C)
    rw [ntSpSig]; linarith
  have h4 : 2 * ntSpSig C + 6 < glLength a := lt_glLength ha0 h
  rw [sdnl_cZ_eq ha0, nodeSa_norm_c, sdnl_η]
  exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])

lemma p1tcMC_contDiff (τ : Equiv.Perm (Fin 3)) : ContDiff ℝ ∞ (p1tcMC τ) := by
  refine contDiff_pi.2 fun i => ?_
  have h : ∀ j, ContDiff ℝ ∞ fun K : ℂ => p1cstG K j := fun j => by
    fin_cases j
    · exact contDiff_id
    · exact contDiff_const.mul contDiff_id
    · exact contDiff_const
  exact h (τ i)

include hσ hs1 in
/-- **A corner chart as a source**, near a point with `a₂ ≠ 0`. -/
theorem p1tc1_src_C (τ : Equiv.Perm (Fin 3)) (c : p1Conf3) {r : ℝ}
    (hr : ∀ (ξ : (ntEuSc C) 0) (a : ℂ) (v : (p1ccE1 C) 0),
      ‖ξ‖ < r → p1ccEt1 C v = p1tcGs a (ntocEta C ξ) →
      P1tcGood (p1csA1_isStdNeck C) (p1ccD1 C) c v)
    {q₀ : (DC) 0} (h₂ : q₀.1.2 ∈ t4kΛ) (hq : ‖q₀.2‖ < r) :
    ∃ (Us : Set ((DC) 0)) (x : (DC) 0 → (p1ccE1 C) 0), IsOpen Us ∧ q₀ ∈ Us ∧
      IsScSmooth (F := ScBanach.const ℂ) Us (fun q => q.1.1) ∧ IsScSmooth Us x ∧
      IsScSmooth (F := ScBanach.const (Fin 3 → ℂ)) Us (fun q => p1tcMC τ (sdnl_cZ q.1.2)) ∧
      ∀ q ∈ Us, q.1.2 ∈ t4kΛ ∧ P1tcGood (p1csA1_isStdNeck C) (p1ccD1 C) c (x q) ∧
        p1ccEt1 C (x q) = p1tcGs q.1.2 (ntocEta C q.2) := by
  obtain ⟨B, hBo, haB, hBΛ, G, hG, hGe⟩ := p1tc1_exists_glue C hσ hs1 h₂
  set Us : Set ((DC) 0) := {q | q.1.2 ∈ B ∧ ‖q.2‖ < r} with hUs
  have hUo : IsOpen Us := (hBo.preimage (continuous_snd.comp continuous_fst)).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hUd : IsScDomain (DC) Us := p1nsi_isScDomain hUo
  have hf : IsScSmooth (E := DC) (F := ScBanach.const (ℂ × ℂ)) Us fun q => q.1 :=
    ((ScBanach.const (ℂ × ℂ)).prodFstOp (ntEuSc C)).isScSmooth hUd
  have hs : IsScSmooth (E := DC) (F := ntEuSc C) Us fun q => q.2 :=
    ((ScBanach.const (ℂ × ℂ)).prodSndOp (ntEuSc C)).isScSmooth hUd
  have key : ∀ {G' : Type} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [CompleteSpace G']
      [FiniteDimensional ℝ G'] {φ : ℂ × ℂ → G'}, ContDiff ℝ ∞ φ →
      IsScSmooth (E := DC) (F := ScBanach.const G') Us fun q => φ q.1 := fun hφ =>
    IsScSmooth.comp (E := DC) (F := ScBanach.const (ℂ × ℂ)) (G := ScBanach.const _) hUd
      (isScDomain_univ _)
      (IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) hφ.contDiffOn) hf
      (mapsTo_univ _ _)
  have h2 := key (φ := fun p => p.2) contDiff_snd
  have hp : IsScSmooth (E := DC) (F := (ScBanach.const ℂ).prod (ntEuSc C)) Us
      fun q => (q.1.2, q.2) := h2.scPair hUd hs
  refine ⟨Us, fun q => G (q.1.2, q.2), hUo, ⟨haB, hq⟩, key contDiff_fst, ?_,
    key ((p1tcMC_contDiff τ).comp (sdnl_contDiff_cZ.comp contDiff_snd)), fun q hq => ?_⟩
  · exact hG.comp hUd (GWMemoir.Neck.isScDomain_famDom hBo) hp fun q hq => hq.1
  · have e := hGe (q.1.2, q.2) hq.1
    exact ⟨hBΛ hq.1, hr q.2 q.1.2 _ hq.2 e, e⟩

include hs1 in
/-- **The point of the splicing core is determined by the glued section.** -/
theorem p1tc1_Gs_inj (hL : C.L = p1NLoc) {a : ℂ × ℂ} (ha : ‖a‖ < ntSpA1 C) (h₂ : a.2 ≠ 0)
    {ξ ξ' : (ntEuSc C) 0} (hξ : ntProj C isCutoff_stdCutoff (p1ccrPar a) ξ = ξ)
    (hξ' : ntProj C isCutoff_stdCutoff (p1ccrPar a) ξ' = ξ')
    (h : p1tcGs a.2 (ntocEta C ξ) = p1tcGs a.2 (ntocEta C ξ')) : ξ = ξ' := by
  refine p1ci_inj01 C hs1 hL isCutoff_stdCutoff p1Std ha hξ hξ' h₂ (funext fun p => ?_)
  have hu : ∀ ζ : (ntEuSc C) 0, ntExp ntCentre3 C.L (ntocEta C ζ) = p1ccUx ζ := fun ζ => by
    rw [hL]; rfl
  change p1Mob p1Std (p1cgGl01 _ _ _ p) = p1Mob p1Std (p1cgGl01 _ _ _ p)
  rw [hu, hu, ← p1tc1_pre_Gs, ← p1tc1_pre_Gs, h]

variable {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hB : IsStdNeck B}
  {hDB : P1NDense hB C.δ C.h0 C.hmono}

include hσ hs1 in
/-- **A corner chart as a target**, near a point with `a₁ = 0`, `a₂ ≠ 0`: the lift gives an
sc-smooth map `Q = ((a₁′, a₂′), ξ′)` into the set of the chart. -/
theorem p1tc1_tgt_C (hL : C.L = p1NLoc) (τ : Equiv.Perm (Fin 3)) {r' : ℝ} {c c' : p1Conf3}
    {N₂ : Set ((p1ccE1 C) 0)} {hσD : P1NSigDisc (p1csA1 C)} {S : ScBanach} {a : S 0 → ℂ}
    {x : S 0 → (p1NEuSc hB C.δ C.h0 C.hmono hDB) 0} {w : S 0 → Fin 3 → ℂ} {s₀ : S 0}
    {x₀' : (p1ccE1 C) 0} {e f : p1Conf3} {V : Set (S 0)} {P : S 0 → ℂ × P1tcW} {K : S 0 → ℂ}
    {X : S 0 → (p1ccE1 C) 0} {q₀' : (DC) 0} (hq₀' : q₀' ∈ p1cuO C isCutoff_stdCutoff r')
    (h₁ : q₀'.1.1 = 0) (h₂ : q₀'.1.2 ≠ 0)
    (hx₀' : p1ccEt1 C x₀' = p1tcGs q₀'.1.2 (ntocEta C q₀'.2))
    (L : P1tc1Lift hB hDB (p1csA1_isStdNeck C) (p1ccD1 C) (p1csA1_glueCharts C) hσD
      isCutoff_stdCutoff (p1tcMC τ) c c' N₂ a x w s₀ x₀' e f (sdnl_cZ q₀'.1.2) V P K X) :
    ∃ (V' : Set (S 0)) (Q : S 0 → (DC) 0), IsOpen V' ∧ s₀ ∈ V' ∧ V' ⊆ V ∧
      IsScSmooth (F := DC) V' Q ∧ Q s₀ = q₀' ∧ ∀ s ∈ V', Q s ∈ p1cuO C isCutoff_stdCutoff r' ∧
        (Q s).1.1 = (P s).1 ∧ (Q s).1.2 ≠ 0 ∧ sdnl_cZ (Q s).1.2 = K s ∧
        p1tcGs (Q s).1.2 (ntocEta C (Q s).2) = p1ccEt1 C (X s) := by
  obtain ⟨m1, m2, m3, m4⟩ := (p1cuO_mem_iff C isCutoff_stdCutoff).1 hq₀'
  set b : ℂ := q₀'.1.2 with hb
  have hbA : ‖b‖ < ntSpA1 C := lt_of_le_of_lt (norm_snd_le q₀'.1) m1
  have hbη := p1tc1_cZ_small C hs1 h₂ hbA
  have hb0 : sdnl_cZ b ≠ 0 := fun h => h₂ (p1pm_cZ_eq_zero.1 h)
  have hVd := p1nsi_isScDomain L.isOpen
  -- the parameter `a₂′`
  set D : Set ℂ := {k | (k / sdnl_cZ b, b) ∈ p1pmDom} with hD
  have hιs : ContDiff ℝ ∞ fun k : ℂ => (k / sdnl_cZ b, b) :=
    (contDiff_id.div_const _).prodMk contDiff_const
  have hDo : IsOpen D := p1pm_isOpen_dom.preimage hιs.continuous
  have h0D : sdnl_cZ b ∈ D := by
    refine ⟨by rw [div_self hb0]; exact one_ne_zero, ?_⟩
    simp only
    rw [div_self hb0, one_mul]; exact hbη
  have hKc : ContinuousOn K V := (L.K_smooth 0).continuousOn_base
  set V₁ : Set (S 0) := V ∩ K ⁻¹' D with hV₁
  have hV₁o : IsOpen V₁ := hKc.isOpen_inter_preimage L.isOpen hDo
  have hV₁d := p1nsi_isScDomain hV₁o
  have hs₁ : s₀ ∈ V₁ := ⟨L.mem, (congrArg (· ∈ D) L.K_base).mpr h0D⟩
  set A₂ : S 0 → ℂ := fun s => p1pm (K s / sdnl_cZ b) b with hA₂
  have hpm : ContDiffOn ℝ ∞ (fun k : ℂ => p1pm (k / sdnl_cZ b) b) D :=
    p1pm_contDiffOn.comp (g := fun p : ℂ × ℂ => p1pm p.1 p.2) hιs.contDiffOn fun k hk => hk
  have hA₂s : IsScSmooth (F := ScBanach.const ℂ) V₁ A₂ :=
    (IsScSmooth.of_contDiffOn_finiteDimensional (E := ScBanach.const ℂ)
      (p1nsi_isScDomain hDo) hpm).comp hV₁d (p1nsi_isScDomain hDo)
      (L.K_smooth.of_subset hV₁d inter_subset_left) fun s hs => hs.2
  have hA₂0 : A₂ s₀ = b := by
    have e1 : A₂ s₀ = p1pm (sdnl_cZ b / sdnl_cZ b) b :=
      congrArg (fun k => p1pm (k / sdnl_cZ b) b) L.K_base
    rw [e1, div_self hb0, p1pm_one]
  have hA₂K : ∀ s ∈ V₁, sdnl_cZ (A₂ s) = K s := fun s hs => by
    rw [hA₂]; simp only; rw [p1pm_cZ hs.2, div_mul_cancel₀ _ hb0]
  obtain ⟨V₂, hV₂o, hs₂, hV₂, ξ, hξ, H⟩ := p1tc1_exists_unglue C hσ hs1 hV₁o hs₁ hA₂s
    (L.smooth.of_subset hV₁d inter_subset_left) (fun s hs => L.eta_zero s hs.1)
    (by rw [hA₂0]; exact ⟨h₂, ntSpA1_half C hbA⟩) (by rw [hA₂0]; exact hbA)
  have hV₂d := p1nsi_isScDomain hV₂o
  have hV₂V : V₂ ⊆ V := hV₂.trans inter_subset_left
  have hP1 : IsScSmooth (F := ScBanach.const ℂ) V₂ fun s => (P s).1 :=
    IsScSmooth.comp (E := S) (F := ScBanach.const (ℂ × P1tcW)) (G := ScBanach.const ℂ)
      (g := fun p => p.1) hV₂d (isScDomain_univ _)
      (IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) contDiff_fst.contDiffOn)
      (L.par_smooth.of_subset hV₂d hV₂V) (mapsTo_univ _ _)
  set Q : S 0 → (DC) 0 := fun s => (((P s).1, A₂ s), ξ s) with hQ
  have hQs : IsScSmooth (F := DC) V₂ Q :=
    (hP1.scPair hV₂d (hA₂s.of_subset hV₂d hV₂)).scPair hV₂d hξ
  -- the projection
  have hpr : ∀ s ∈ V₂, ‖(Q s).1‖ < ntSpA1 C →
      ntProj C isCutoff_stdCutoff (p1ccrPar (Q s).1) (Q s).2 = (Q s).2 := fun s hs hn => by
    refine (H s hs).2.2.2.2 _ ?_ (p1ci_norm_par C hn)
    by_cases h : (P s).1 = 0
    · exact Or.inl h
    · have hlt := L.fst_lt s (hV₂V hs)
      exact Or.inr ⟨⟨h, saA1_half _ hlt⟩, p1np_saK h hlt _ (L.proj s (hV₂V hs))⟩
  have hQ1 : (Q s₀).1 = q₀'.1 := by
    refine Prod.ext ?_ hA₂0
    change (P s₀).1 = _
    rw [L.par_base, h₁]
  have hQ0 : Q s₀ = q₀' := by
    refine Prod.ext hQ1 (p1tc1_Gs_inj C hs1 hL (a := q₀'.1) m1 h₂ ?_ m2 ?_)
    · rw [← hQ1]; exact hpr s₀ hs₂ (by rw [hQ1]; exact m1)
    · have e1 := (H s₀ hs₂).2.2.2.1
      rw [hA₂0, L.base, hx₀'] at e1
      exact e1
  have hQc : ContinuousOn Q V₂ := (hQs 0).continuousOn_base
  set V₃ : Set (S 0) := V₂ ∩ Q ⁻¹' {q | ‖q.1‖ < ntSpA1 C ∧ ‖q.2‖ < r' ∧ ‖q.1‖ < p1cuRho C} with hV₃
  have hV₃o : IsOpen V₃ := hQc.isOpen_inter_preimage hV₂o
    ((isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt continuous_snd.norm continuous_const).inter
        (isOpen_lt continuous_fst.norm continuous_const)))
  refine ⟨V₃, Q, hV₃o, ⟨hs₂, by change _ ∧ _; rw [hQ0]; exact ⟨m1, m3, m4⟩⟩,
    inter_subset_left.trans hV₂V, hQs.of_subset (p1nsi_isScDomain hV₃o) inter_subset_left, hQ0,
    fun s hs => ⟨(p1cuO_mem_iff C isCutoff_stdCutoff).2 ⟨hs.2.1, hpr s hs.1 hs.2.1, hs.2.2⟩, rfl,
      (H s hs.1).1.1, hA₂K s (hV₂ hs.1), (H s hs.1).2.2.2.1⟩⟩

end Corner

/-! ## 2. Charts at `D₁₂₃` -/

section Tree

variable (C : NTChart sphTree2 ntCentre2) (hle : P1NBLe C)

set_option quotPrecheck false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)
set_option quotPrecheck false in
local notation "EU2" => p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)

/-- **A chart at `D₁₂₃` as a source.** -/
theorem p1tc1_src_T {l κ₀ : ℂ} (hl : l ≠ 0) (c : p1Conf3) {r : ℝ}
    (hr : ∀ x : (EU2) 0, ‖x‖ < r → p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) x
      (Sum.inl (pt 0)) = 0 → P1tcGood (p1nb_isStdNeck C) (p1nb_dense C) c x)
    (hE : P1TripObjE0 C) {z₀ : (ET) 0} (hκ : κ₀ + z₀.1.1 ≠ 0) (hz : ‖(p1ttJ C hle z₀).2‖ < r) :
    ∃ Us : Set ((ET) 0), IsOpen Us ∧ z₀ ∈ Us ∧
      IsScSmooth (F := ScBanach.const ℂ) Us (fun z => (p1ttJ C hle z).1) ∧
      IsScSmooth (F := EU2) Us (fun z => (p1ttJ C hle z).2) ∧
      IsScSmooth (F := ScBanach.const (Fin 3 → ℂ)) Us (fun z => p1tcMT l (κ₀ + z.1.1)) ∧
      ∀ z ∈ Us, P1tcGood (p1nb_isStdNeck C) (p1nb_dense C) c (p1ttJ C hle z).2 := by
  have hJ := isScSmooth_p1ttJ C hle
  have hJc : Continuous (p1ttJ C hle) := continuousOn_univ.1 (hJ 0).continuousOn_base
  set Us : Set ((ET) 0) := {z | κ₀ + z.1.1 ≠ 0 ∧ ‖(p1ttJ C hle z).2‖ < r} with hUs
  have hUo : IsOpen Us := (isOpen_ne.preimage (continuous_const.add
    (continuous_fst.comp continuous_fst))).inter (isOpen_lt (continuous_snd.comp hJc).norm
      continuous_const)
  have hUd : IsScDomain (ET) Us := p1nsi_isScDomain hUo
  have hJ' := hJ.of_subset hUd (subset_univ _)
  have hf : IsScSmooth (E := ET) (F := ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) Us
      fun z => z.1 :=
    ((ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))).prodFstOp (ntEuSc C)).isScSmooth hUd
  have hO : IsOpen {p : ℂ × (Fin sphTree2.k → ℂ) | κ₀ + p.1 ≠ 0} :=
    isOpen_ne.preimage (continuous_const.add continuous_fst)
  have hw : ContDiffOn ℝ ∞ (fun p : ℂ × (Fin sphTree2.k → ℂ) => p1tcMT l (κ₀ + p.1))
      {p | κ₀ + p.1 ≠ 0} := by
    refine contDiffOn_pi.2 fun i => ?_
    fin_cases i
    · exact contDiffOn_const
    · exact contDiffOn_const
    · have h1 : ContDiffOn ℝ ∞ (fun p : ℂ × (Fin sphTree2.k → ℂ) => l * (κ₀ + p.1))
          {p | κ₀ + p.1 ≠ 0} :=
        (contDiff_const.mul (contDiff_const.add contDiff_fst)).contDiffOn
      have h2 := h1.inv fun p hp => mul_ne_zero hl hp
      exact h2.congr fun p _ => one_div _
  refine ⟨Us, hUo, ⟨hκ, hz⟩, ?_, ?_, ?_, fun z hz => hr _ hz.2 (p1to_eta_zero C hle hE _)⟩
  · exact IsScSmooth.comp (G := ScBanach.const ℂ) hUd (isScDomain_univ _)
      ((ScBanach.prodFstOp (ScBanach.const ℂ) (EU2)).isScSmooth (isScDomain_univ _)) hJ'
      (mapsTo_univ _ _)
  · exact IsScSmooth.comp hUd (isScDomain_univ _)
      ((ScBanach.prodSndOp (ScBanach.const ℂ) (EU2)).isScSmooth (isScDomain_univ _)) hJ'
      (mapsTo_univ _ _)
  · exact (IsScSmooth.of_contDiffOn_finiteDimensional
      (E := ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) (p1nsi_isScDomain hO) hw).comp hUd
      (p1nsi_isScDomain hO) hf fun z hz => hz.1

variable {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hB : IsStdNeck B}
  {hDB : P1NDense hB C.δ C.h0 C.hmono}

/-- The set of the chart in the coordinates `(κ, a, η)`. -/
lemma p1tc1_mem_O {Λ₀ : Set ℂ} {κ₀ k a : ℂ} {r ρ : ℝ} {x : (EU2) 0} (hk : k ∈ Λ₀)
    (h1 : ‖a‖ < saA1 (p1nb_glueCharts C))
    (h2 : p1NProj (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
      (p1nb_sigDisc C) isCutoff_stdCutoff a x = x) (h3 : ‖x‖ < r) (h4 : ‖a‖ < min ρ (ntSpA1 C))
    (hE : x.1 ∈ ntEu C) {z : (ET) 0} (e1 : z.1.1 = k - κ₀) (e2 : ∀ j, z.1.2 j = a)
    (e3 : z.2.1 = x.1) : z ∈ p1t1O C isCutoff_stdCutoff Λ₀ κ₀ r ρ := by
  have hy := (mem_p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
    (p1nb_glueCharts C) (p1nb_sigDisc C) C.hδ0 isCutoff_stdCutoff (r := r) (x := (a, x))).2
    ⟨h1, h2, h3⟩
  have h := p1tv_mem_O C isCutoff_stdCutoff (κ₀ := κ₀) (ρ := ρ) hk hy
    (lt_of_lt_of_le h4 (min_le_right _ _)) (lt_of_lt_of_le h4 (min_le_left _ _)) hE
  obtain ⟨⟨z1, z2⟩, z3⟩ := z
  obtain rfl : z1 = k - κ₀ := e1
  obtain rfl : z2 = fun _ => a := funext e2
  obtain rfl : z3 = ⟨x.1, hE⟩ := Subtype.ext e3
  exact h

/-- **A chart at `D₁₂₃` as a target**: the lift gives an sc-smooth map `Q = (κ′ - κ₀, a′, X)` into
the set of the chart. -/
theorem p1tc1_tgt_T (hEc : P1TripEc C) {l κ₀ : ℂ} {Λ₀ : Set ℂ} (hΛo : IsOpen Λ₀) {r' ρ' : ℝ}
    {c c' : p1Conf3} {N₂ : Set ((EU2) 0)} {S : ScBanach} {a : S 0 → ℂ}
    {x : S 0 → (p1NEuSc hB C.δ C.h0 C.hmono hDB) 0} {w : S 0 → Fin 3 → ℂ} {s₀ : S 0}
    {x₀' : (EU2) 0} {e f : p1Conf3} {V : Set (S 0)} {P : S 0 → ℂ × P1tcW} {K : S 0 → ℂ}
    {X : S 0 → (EU2) 0} {z₀' : (ET) 0} (hz₀' : z₀' ∈ p1t1O C isCutoff_stdCutoff Λ₀ κ₀ r' ρ')
    (hr' : ‖(p1ttJ C hle z₀').2‖ < r') (h₁ : (p1ttJ C hle z₀').1 = 0)
    (hx₀' : x₀' = (p1ttJ C hle z₀').2)
    (L : P1tc1Lift hB hDB (p1nb_isStdNeck C) (p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C)
      isCutoff_stdCutoff (p1tcMT l) c c' N₂ a x w s₀ x₀' e f (κ₀ + z₀'.1.1) V P K X) :
    ∃ (V' : Set (S 0)) (Q : S 0 → (ET) 0), IsOpen V' ∧ s₀ ∈ V' ∧ V' ⊆ V ∧
      IsScSmooth (F := ET) V' Q ∧ Q s₀ = z₀' ∧
      ∀ s ∈ V', Q s ∈ p1t1O C isCutoff_stdCutoff Λ₀ κ₀ r' ρ' ∧
        (p1ttJ C hle (Q s)).1 = (P s).1 ∧ κ₀ + (Q s).1.1 = K s ∧ (p1ttJ C hle (Q s)).2 = X s := by
  have hVd := p1nsi_isScDomain L.isOpen
  have hE' : ∀ s ∈ V, (X s).1 ∈ ntEu C := fun s hs => by
    obtain ⟨k1, -, k2, -⟩ := p1NEta_spec (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (X s)
    exact hEc _ (X s).2 ⟨_, k1, k2, L.eta_zero s hs⟩
  set Y : S 0 → (ntEuSc C) 0 := scCod (nt_isScSubspace_Eu C) fun s => (X s).1 with hY
  have hXv : IsScSmooth (F := blocks C.A C.δ C.h0 C.hmono) V fun s => (X s).1 :=
    IsScSmooth.comp hVd (isScDomain_univ _) ((p1ncbIncl (p1n_isScSubspace_Eu
      (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C))).isScSmooth (isScDomain_univ _)) L.smooth
      (mapsTo_univ _ _)
  have hYs : IsScSmooth V Y := isScSmooth_scCod _ L.isOpen hXv hE'
  have hYv : ∀ s ∈ V, (Y s).1 = (X s).1 := fun s hs => scCod_val _ (hE' s hs)
  have hYX : ∀ s ∈ V, p1nbIncl C hle (Y s) = X s := fun s hs =>
    Subtype.ext ((p1nbIncl_val C hle _).trans (hYv s hs))
  set Q : S 0 → (ET) 0 := fun s => ((K s - κ₀, fun _ => (P s).1), Y s) with hQ
  have hφ : ContDiff ℝ ∞ fun p : (ℂ × P1tcW) × ℂ =>
      ((p.2 - κ₀, fun _ => p.1.1) : ℂ × (Fin sphTree2.k → ℂ)) :=
    (contDiff_snd.sub contDiff_const).prodMk (contDiff_pi.2 fun _ =>
      contDiff_fst.comp contDiff_fst)
  have hφ₁ : IsScSmooth (E := (ScBanach.const (ℂ × P1tcW)).prod (ScBanach.const ℂ))
      (F := ScBanach.const (ℂ × (Fin sphTree2.k → ℂ))) univ
      (fun p : (ℂ × P1tcW) × ℂ => ((p.2 - κ₀, fun _ => p.1.1) : ℂ × (Fin sphTree2.k → ℂ))) :=
    IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) hφ.contDiffOn
  have hQs : IsScSmooth (F := ET) V Q :=
    (hφ₁.comp hVd (isScDomain_univ _) (L.par_smooth.scPair hVd L.K_smooth)
      (mapsTo_univ _ _)).scPair hVd hYs
  have hJQ : ∀ s ∈ V, p1ttJ C hle (Q s) = ((P s).1, X s) := fun s hs => Prod.ext rfl (hYX s hs)
  have hQ0 : Q s₀ = z₀' := by
    refine Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)
    · change K s₀ - κ₀ = _
      rw [L.K_base]; exact add_sub_cancel_left _ _
    · funext j
      change (P s₀).1 = _
      rw [L.par_base, ← h₁, p1ttJ_fst]
      rw [p1nb_fin_eq j]
    · rw [show (Q s₀).2 = Y s₀ from rfl, hYv s₀ L.mem, L.base, hx₀']
      exact p1ttJ_snd_val z₀'
  have hQc : ContinuousOn Q V := (hQs 0).continuousOn_base
  have hXc : ContinuousOn X V := (L.smooth 0).continuousOn_base
  have hP1c : ContinuousOn (fun s => (P s).1) V := (L.par_smooth 0).continuousOn_base.fst
  have hKc : ContinuousOn K V := (L.K_smooth 0).continuousOn_base
  obtain ⟨n1, n2⟩ := hz₀'
  have hρ' : 0 < ρ' := lt_of_le_of_lt (norm_nonneg _) n2
  set V' : Set (S 0) := (V ∩ K ⁻¹' Λ₀) ∩ ((V ∩ X ⁻¹' {x | ‖x‖ < r'}) ∩
    (V ∩ (fun s => (P s).1) ⁻¹' {p | ‖p‖ < min ρ' (ntSpA1 C)})) with hV'
  have hV'o : IsOpen V' := (hKc.isOpen_inter_preimage L.isOpen hΛo).inter
    ((hXc.isOpen_inter_preimage L.isOpen (isOpen_lt continuous_norm continuous_const)).inter
      (hP1c.isOpen_inter_preimage L.isOpen (isOpen_lt continuous_norm continuous_const)))
  have hsub : V' ⊆ V := fun s hs => hs.1.1
  refine ⟨V', Q, hV'o, ⟨⟨L.mem, ?_⟩, ⟨L.mem, ?_⟩, L.mem, ?_⟩, hsub,
    hQs.of_subset (p1nsi_isScDomain hV'o) hsub, hQ0, fun s hs => ⟨?_, ?_, ?_, ?_⟩⟩
  · change K s₀ ∈ Λ₀
    rw [L.K_base]; exact ((p1tuO_mem_iff C isCutoff_stdCutoff).1 n1).1
  · change ‖X s₀‖ < r'
    rw [L.base, hx₀']; exact hr'
  · change ‖(P s₀).1‖ < _
    rw [L.par_base, norm_zero]; exact lt_min hρ' (ntSpA1_pos C)
  · have hsV := hsub hs
    exact p1tc1_mem_O C hs.1.2 (L.fst_lt s hsV) (L.proj s hsV) hs.2.1.2 hs.2.2.2 (hE' s hsV)
      (z := Q s) rfl (fun _ => rfl) (hYv s hsV)
  · rw [hJQ s (hsub hs)]
  · exact add_sub_cancel _ _
  · rw [hJQ s (hsub hs)]

end Tree

end GWMemoir
