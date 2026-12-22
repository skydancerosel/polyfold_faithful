import GWMemoir.P1NN110
import GWMemoir.P1NN88
import GWMemoir.P1NSmInv9

/-!
# The moved stabilization point at every position on the main sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73).

For `x ∈ E_{u₀}` the section `η_x` on the main sphere is given by the two sections
`A_x = ψ ι η_x` and `Z_x` (`GWMemoir.p1nf4Aq`, `GWMemoir.p1nf4Zq`, for the constant family
`M = id`), which extend over the node, and `exp(η_x)(y) = N(K(y, A_x(y), Z_x(y)))` where the height
of `y` is at most `H < 1` (`GWMemoir.p1ng1KE_act`).  Read in the discs of an atlas of the smooth
sphere they are sc-smooth in `(y, x)` (`GWMemoir.P1NN110`).

* **`p1ng1_exists_reading`**: near every `Q ≠ e₂` a family of readings `R` with the hypotheses of
  `GWMemoir.p1ng1_sharp` and `exp(η_x)(ψ_z⁻¹ X) = N(K(ψ_z⁻¹ X, R(x, X)))`;
* **`p1ng1_moved`**: `P1ng1Moved` at every `Q ≠ e₀, ±e₂`, when
  `M_{c'} ∘ exp(η_{x₀'}) = M_c ∘ exp(η_{x₀}) ∘ μ_Q` and `M_{c'} ∘ exp(η_{x₀'})` has an injective
  derivative at `e₁`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (famDom)

noncomputable section

namespace GWMemoir

section Reading

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (h1 : ∀ j, A.s0 j = 1)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

lemma p1ng1_tcc_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    tangentCoordChange 𝓘(ℝ, E) (0 : E) (0 : E) (0 : E) v = v :=
  tangentCoordChange_self (mem_extChartAt_source (I := 𝓘(ℝ, E)) (0 : E))

/-- The reading of a function into a vector space. -/
lemma p1ng1Fam_cst {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : ScBanach} (As : SectionAtlas (E := E2) sphere3 ncMU)
    (i : Fin As.nd) (η : S 0 → Section E sphere3) (x : S 0) (X : E2) :
    p1ng1Fam (p1nsCst E As) i η x X = η x ((extChartAt 𝓘(ℝ, E2) (As.center i)).symm X) :=
  p1ng1_tcc_zero _

/-- The points of the chart ball of radius `ε/4` lie in the open core. -/
lemma p1ng1_core_of_lt {z : sphere3.S} {ε : ℝ} (hε : 0 < ε) {X : E2}
    (hX : ‖X - extChartAt 𝓘(ℝ, E2) z z‖ < ε / 4) : placeInv (X := sphere3) z ε X ∈ p1g23Core := by
  set w := X - extChartAt 𝓘(ℝ, E2) z z with hw
  have h1 : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]
  have h2 : ‖w‖ ^ 2 < (ε / 4) ^ 2 := by
    have := norm_nonneg w
    nlinarith
  change (ε⁻¹ • w) 0 ^ 2 + ((ε⁻¹ • w) 1 + 1 / 2 - 1 / 2) ^ 2 < 1 / 16
  have e : (ε⁻¹ • w) 0 ^ 2 + ((ε⁻¹ • w) 1 + 1 / 2 - 1 / 2) ^ 2 = (w 0 ^ 2 + w 1 ^ 2) / ε ^ 2 := by
    rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [e, ← h1, div_lt_iff₀ (by positivity)]
  linarith

/-- The two sections `(A_x, Z_x)` at `ψ_z⁻¹ X`, with the cut-off height `H`. -/
def p1ng1RAZ (H : ℝ) (z : S2) (x : EU 0) (X : E2) : E3 × E2 :=
  (p1nf4Aq hA δ h0 hmono hD (fun _ : ℝ => p1Std) (((0 : ℝ), x) : ((ScBanach.const ℝ).prod EU) 0)
      ((extChartAt 𝓘(ℝ, E2) z).symm X),
    p1nf4Zq hA δ h0 hmono hD (fun _ : ℝ => p1Std) (p1ng1Phi H)
      (((0 : ℝ), x) : ((ScBanach.const ℝ).prod EU) 0) ((extChartAt 𝓘(ℝ, E2) z).symm X))

/-- The point `N(K(ψ_z⁻¹ X, A, Z))`, followed by `M_c`. -/
def p1ng1Pz (c : p1Conf3) (z : S2) (w : E2 × E3 × E2) : S2 :=
  p1Mob c (retr (p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm w.1) w.2.1 w.2.2))

lemma p1ng1_KE_id {H : ℝ} (hH : H < 1) (x : EU 0) {y : S2} (hy : p1nsHt y ≤ H) :
    p1nnKE y (p1nf4Aq hA δ h0 hmono hD (fun _ : ℝ => p1Std)
        (((0 : ℝ), x) : ((ScBanach.const ℝ).prod EU) 0) y)
      (p1nf4Zq hA δ h0 hmono hD (fun _ : ℝ => p1Std) (p1ng1Phi H)
        (((0 : ℝ), x) : ((ScBanach.const ℝ).prod EU) 0) y) =
      ((p1NPre p1NLoc (ηe x) (Sum.inl y) : S2) : E3) := by
  have hid : p1nf4Mu (fun _ : ℝ => p1Std) 0 y = y := p1Mob_std _
  have h := p1ng1KE_act hA δ h0 hmono hD (cf := fun _ : ℝ => p1Std) hH
    (((0 : ℝ), x) : ((ScBanach.const ℝ).prod EU) 0) (y := y)
    (by change p1nsHt (p1nf4Mu (fun _ : ℝ => p1Std) 0 y) ≤ H; rw [hid]; exact hy)
  have key : ∀ w, p1nf4Mu (fun _ : ℝ => p1Std) 0 y = w →
      p1nnKE w (p1nf4Aq hA δ h0 hmono hD (fun _ : ℝ => p1Std)
        (((0 : ℝ), x) : ((ScBanach.const ℝ).prod EU) 0) y)
      (p1nf4Zq hA δ h0 hmono hD (fun _ : ℝ => p1Std) (p1ng1Phi H)
        (((0 : ℝ), x) : ((ScBanach.const ℝ).prod EU) 0) y) =
      ((p1NPre p1NLoc (ηe x) (Sum.inl w) : S2) : E3) := by
    rintro _ rfl; exact h
  exact key y hid

lemma p1ng1_retr_RAZ {H : ℝ} (hH : H < 1) (c : p1Conf3) (z : S2) (x : EU 0) {X : E2}
    (hX : p1nsHt ((extChartAt 𝓘(ℝ, E2) z).symm X) ≤ H) :
    p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm X) (p1ng1RAZ hA δ h0 hmono hD H z x X).1
        (p1ng1RAZ hA δ h0 hmono hD H z x X).2 ≠ 0 ∧
      p1ng1Pz c z (X, p1ng1RAZ hA δ h0 hmono hD H z x X) =
        p1nnU0 c x (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm X)) := by
  have h := p1ng1_KE_id hA δ h0 hmono hD hH x hX
  have h' : p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm X) (p1ng1RAZ hA δ h0 hmono hD H z x X).1
        (p1ng1RAZ hA δ h0 hmono hD H z x X).2 =
      ((p1NPre p1NLoc (ηe x) (Sum.inl ((extChartAt 𝓘(ℝ, E2) z).symm X)) : S2) : E3) := h
  refine ⟨by rw [h']; exact ne_zero_of_mem_unit_sphere _, ?_⟩
  change p1Mob c (retr (p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm X)
    (p1ng1RAZ hA δ h0 hmono hD H z x X).1 (p1ng1RAZ hA δ h0 hmono hD H z x X).2)) = _
  rw [h', retr_coe]
  rfl

/-- `N ∘ K` is `C^∞` where `K ≠ 0`. -/
lemma p1ng1_contMDiffAt_Pz (c : p1Conf3) (z : S2) {w : E2 × E3 × E2}
    (hw : p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm w.1) w.2.1 w.2.2 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E2 × E3 × E2) 𝓘(ℝ, E2) ∞ (p1ng1Pz c z) w := by
  have hcs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z).symm := fun X =>
    (contMDiffOn_extChartAt_symm (n := ∞) z).contMDiffAt
      ((isOpen_extChartAt_target z).mem_nhds (s2_mem_target z X))
  have h1 : ContMDiffAt 𝓘(ℝ, E2 × E3 × E2) (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))) ∞
      (fun w : E2 × E3 × E2 => ((extChartAt 𝓘(ℝ, E2) z).symm w.1, w.2.1, w.2.2)) w :=
    (hcs.contMDiffAt.comp w contDiff_fst.contMDiff.contMDiffAt).prodMk
      ((contDiff_fst.comp contDiff_snd).contMDiff.contMDiffAt.prodMk
        (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffAt)
  have h2 := ContMDiffAt.comp (I' := 𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2)))
    (g := fun q : S2 × E3 × E2 => p1nnKE q.1 q.2.1 q.2.2) w
    (contMDiffAt_p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm w.1) w.2.1 w.2.2) h1
  have h3 := ContMDiffAt.comp (I' := 𝓘(ℝ, E3)) (g := retr) w (ncM_contMDiffAt_retr hw) h2
  exact ContMDiffAt.comp (g := p1Mob c) w (contMDiff_p1Mob_left c).contMDiffAt h3

/-- The set where `K ≠ 0` and the point lies in the chart at `t`. -/
def p1ng1Wz (c : p1Conf3) (z t : S2) : Set (E2 × E3 × E2) :=
  {w | p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm w.1) w.2.1 w.2.2 ≠ 0 ∧
    p1ng1Pz c z w ∈ (extChartAt 𝓘(ℝ, E2) t).source}

lemma isOpen_p1ng1Wz (c : p1Conf3) (z t : S2) : IsOpen (p1ng1Wz c z t) := by
  have hcs : Continuous (extChartAt 𝓘(ℝ, E2) z).symm := p1nn_continuous_symm z
  have hKE : Continuous fun q : S2 × E3 × E2 => p1nnKE q.1 q.2.1 q.2.2 :=
    continuous_iff_continuousAt.2 fun q => (contMDiffAt_p1nnKE q.1 q.2.1 q.2.2).continuousAt
  have hK : Continuous fun w : E2 × E3 × E2 =>
      p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm w.1) w.2.1 w.2.2 := by
    have h := hKE.comp ((hcs.comp continuous_fst).prodMk
      (continuous_snd : Continuous fun w : E2 × E3 × E2 => w.2))
    exact h
  have h1 : IsOpen {w : E2 × E3 × E2 |
      p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm w.1) w.2.1 w.2.2 ≠ 0} :=
    isOpen_compl_singleton.preimage hK
  have h2 : ContinuousOn (p1ng1Pz c z) {w : E2 × E3 × E2 |
      p1nnKE ((extChartAt 𝓘(ℝ, E2) z).symm w.1) w.2.1 w.2.2 ≠ 0} := fun w hw => by
    have h3 := (p1ng1_contMDiffAt_Pz c z hw).continuousAt
    exact h3.continuousWithinAt
  have h4 := h2.isOpen_inter_preimage h1 (isOpen_extChartAt_source (I := 𝓘(ℝ, E2)) t)
  exact h4

lemma contDiffOn_p1ng1Wz (c : p1Conf3) (z t : S2) :
    ContDiffOn ℝ ∞ (fun w => extChartAt 𝓘(ℝ, E2) t (p1ng1Pz c z w)) (p1ng1Wz c z t) := by
  intro w hw
  have h1 := ContMDiffAt.comp (g := extChartAt 𝓘(ℝ, E2) t) w
    (contMDiffAt_extChartAt' (by rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hw.2))
    (p1ng1_contMDiffAt_Pz c z hw.1)
  exact (contMDiffAt_iff_contDiffAt.1 h1).contDiffWithinAt

include hG h1 in
/-- **The readings near a point `Q ≠ e₂` of the main sphere.** -/
theorem p1ng1_exists_reading {Q : S2} (hQ2 : Q ≠ pt 2) :
    ∃ (H : ℝ) (z : S2) (B : Set E2) (X₀ : E2), H < 1 ∧ IsOpen B ∧ X₀ ∈ B ∧
      (extChartAt 𝓘(ℝ, E2) z).symm X₀ = Q ∧
      (∀ X ∈ B, p1nsHt ((extChartAt 𝓘(ℝ, E2) z).symm X) ≤ H) ∧
      IsScSmooth (F := ScBanach.const (E3 × E2)) (famDom EU B)
        (fun w : ((ScBanach.const E2).prod EU) 0 => p1ng1RAZ hA δ h0 hmono hD H z w.2 w.1) ∧
      ∀ x, ∀ X ∈ B, DifferentiableAt ℝ (p1ng1RAZ hA δ h0 hmono hD H z x) X ∧
        ContinuousAt (fun p : EU 0 × E2 => p1ng1RAZ hA δ h0 hmono hD H z p.1 p.2) (x, X) ∧
        ContinuousAt (fun p : EU 0 × E2 =>
          fderiv ℝ (p1ng1RAZ hA δ h0 hmono hD H z p.1) p.2) (x, X) := by
  -- the height
  have hQ1 : p1nsHt Q < 1 := not_le.1 fun h => hQ2 (p1ng1_eq_pt2_of_ht h)
  obtain ⟨H, hHQ, hH1⟩ := exists_between hQ1
  -- the atlas of the smooth sphere
  obtain ⟨As, hAs, hcov⟩ := exists_atlas_openCores
  obtain ⟨i, hiQ, hi⟩ := hcov Q
  set z : S2 := As.center i with hz
  set X₀ : E2 := extChartAt 𝓘(ℝ, E2) z Q with hX₀
  have hX₀Q : (extChartAt 𝓘(ℝ, E2) z).symm X₀ = Q := (extChartAt 𝓘(ℝ, E2) z).left_inv hiQ
  have hcs : Continuous (extChartAt 𝓘(ℝ, E2) z).symm := p1nn_continuous_symm z
  -- the two families
  have hcf : ∀ κ ∈ (univ : Set ℝ), ContMDiffAt 𝓘(ℝ, ℝ) p1I3 ∞ (fun _ : ℝ => p1Std) κ :=
    fun _ _ => contMDiffAt_const
  obtain ⟨B₁, hB₁o, h0B₁, -, X1, hX1, hX1r⟩ := p1nf4_exists_muInputs hA δ h0 hmono hD hG h1
    As δ h0 hmono isOpen_univ hcf (mem_univ (0 : ℝ))
  obtain ⟨B₂, hB₂o, h0B₂, -, X2, hX2, hX2r⟩ := p1nf4_exists_muZInputs hA δ h0 hmono hD hG h1
    As δ h0 hmono isOpen_univ hcf (p1ng1Phi H) (p1ng1Phi_near hH1) (mem_univ (0 : ℝ))
  have hU := isScDomain_univ EU
  set Y1 : EU 0 → (blocks (p1nsCst E3 As) δ h0 hmono) 0 := fun x =>
    X1 (((0 : ℝ), x) : ((ScBanach.const ℝ).prod EU) 0) with hY1
  set Y2 : EU 0 → (blocks (p1nsCst E2 As) δ h0 hmono) 0 := fun x =>
    X2 (((0 : ℝ), x) : ((ScBanach.const ℝ).prod EU) 0) with hY2
  have hY1s : IsScSmooth univ Y1 := by
    have h := IsScSmooth.comp hU (Neck.isScDomain_famDom hB₁o) hX1
      ((p1ng1In EU).isScSmooth hU) fun x _ => h0B₁
    exact h
  have hY2s : IsScSmooth univ Y2 := by
    have h := IsScSmooth.comp hU (Neck.isScDomain_famDom hB₂o) hX2
      ((p1ng1In EU).isScSmooth hU) fun x _ => h0B₂
    exact h
  set η1 : EU 0 → Section E3 sphere3 := fun x => p1nf4Aq hA δ h0 hmono hD
    (fun _ : ℝ => p1Std) (((0 : ℝ), x) : ((ScBanach.const ℝ).prod EU) 0) with hη1
  set η2 : EU 0 → Section E2 sphere3 := fun x => p1nf4Zq hA δ h0 hmono hD
    (fun _ : ℝ => p1Std) (p1ng1Phi H) (((0 : ℝ), x) : ((ScBanach.const ℝ).prod EU) 0) with hη2
  have hr1 : ∀ x, IsRep (A := p1nsCst E3 As) (η1 x) (Y1 x) := fun x => hX1r _ h0B₁
  have hr2 : ∀ x, IsRep (A := p1nsCst E2 As) (η2 x) (Y2 x) := fun x => hX2r _ h0B₂
  have hc1 : ∀ x, IsContSection (X := sphere3) (fun _ => (0 : E3)) (η1 x) := fun x y => by
    have h := (p1nf4_continuous_Aq hA δ h0 hmono hD (cf := fun _ : ℝ => p1Std)
      (((0 : ℝ), x) : ((ScBanach.const ℝ).prod EU) 0)).continuousAt (x := y)
    refine h.congr (Eventually.of_forall fun w => ?_)
    exact (p1ng1_tcc_zero _).symm
  have hc2 : ∀ x, IsContSection (X := sphere3) (fun _ => (0 : E2)) (η2 x) := fun x y => by
    have h := (p1ng1_continuous_Zq hA δ h0 hmono hD (cf := fun _ : ℝ => p1Std) (p1ng1Phi H)
      (((0 : ℝ), x) : ((ScBanach.const ℝ).prod EU) 0)).continuousAt (x := y)
    refine h.congr (Eventually.of_forall fun w => ?_)
    exact (p1ng1_tcc_zero _).symm
  have e1 : ∀ x, p1ng1Fam (p1nsCst E3 As) i η1 x =
      fun X => (p1ng1RAZ hA δ h0 hmono hD H z x X).1 := by
    intro x
    funext X
    have h : p1ng1Fam (p1nsCst E3 As) i η1 x X = η1 x ((extChartAt 𝓘(ℝ, E2) z).symm X) :=
      p1ng1Fam_cst As i η1 x X
    rw [h]
    rfl
  have e2 : ∀ x, p1ng1Fam (p1nsCst E2 As) i η2 x =
      fun X => (p1ng1RAZ hA δ h0 hmono hD H z x X).2 := by
    intro x
    funext X
    have h : p1ng1Fam (p1nsCst E2 As) i η2 x X = η2 x ((extChartAt 𝓘(ℝ, E2) z).symm X) :=
      p1ng1Fam_cst (E := E2) As i η2 x X
    rw [h]
    simp only [hη2, p1ng1RAZ]
  -- the neighbourhood
  have hcore : X₀ ∈ p1ng1Cr (p1nsCst E3 As) i := by
    have h2 : ‖X₀ - extChartAt 𝓘(ℝ, E2) z z‖ < As.ε i / 4 := by
      rw [← dist_eq_norm]; exact mem_ball.1 hi
    exact p1ng1_core_of_lt (As.ε_pos i) h2
  set q : E2 → ℝ × ℝ := placeInv (X := sphere3) (As.center i) (As.ε i) with hq
  have hq₀D : q X₀ ∈ discD := mem_discD_of_core (le_of_lt hcore)
  obtain ⟨ρ', hρ', hρD⟩ := Metric.isOpen_iff.1 isOpen_discD _ hq₀D
  have hρ : 0 < ρ' / 2 := by positivity
  have hD' : ball (q X₀) (2 * (ρ' / 2)) ⊆ discD := by
    rw [mul_div_cancel₀ _ two_ne_zero]; exact hρD
  set B : Set E2 := (p1ng1Cr (p1nsCst E3 As) i ∩ q ⁻¹' ball (q X₀) (ρ' / 2)) ∩
    {X | p1nsHt ((extChartAt 𝓘(ℝ, E2) z).symm X) < H} with hB
  have hBo : IsOpen B := ((isOpen_p1ng1Cr i).inter
    (isOpen_ball.preimage (contDiff_placeInv _ _).continuous)).inter
    (isOpen_lt (contMDiff_p1nsHt.continuous.comp hcs) continuous_const)
  have hs1 := p1ng1Fam_isScSmooth δ h0 hmono continuous_const hc1 hr1 hY1s i hBo hρ
    (fun X hX => hX.1.2) hD'
  have hs2 := p1ng1Fam_isScSmooth δ h0 hmono continuous_const hc2 hr2 hY2s i hBo hρ
    (fun X hX => hX.1.2) hD'
  have hY1c : Continuous Y1 := continuousOn_univ.1 (hY1s 0).continuousOn_base
  have hY2c : Continuous Y2 := continuousOn_univ.1 (hY2s 0).continuousOn_base
  refine ⟨H, z, B, X₀, hH1, hBo, ⟨⟨hcore, mem_ball_self hρ⟩, ?_⟩, hX₀Q, fun X hX => hX.2.le,
    ?_, fun x X hX => ?_⟩
  · change p1nsHt ((extChartAt 𝓘(ℝ, E2) z).symm X₀) < H
    rw [hX₀Q]; exact hHQ
  · have hd := Neck.isScDomain_famDom (X := EU) hBo
    have hid : IsScSmooth (E := (ScBanach.const E3).prod (ScBanach.const E2))
        (F := ScBanach.const (E3 × E2)) univ (fun p => p) :=
      IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) contDiffOn_id
    simp only [e1] at hs1
    simp only [e2] at hs2
    have h := IsScSmooth.comp hd (isScDomain_univ _) hid (hs1.scPair hd hs2) (mapsTo_univ _ _)
    exact h
  · obtain ⟨a1, a2, a3⟩ := p1ng1Fam_continuousAt δ h0 hmono sphere3_chartsOnto
      contMDiff_const (p1nsCst_discsInCharts As) hc1 hr1 hY1c i x hX.1.1
    obtain ⟨b1, b2, b3⟩ := p1ng1Fam_continuousAt δ h0 hmono sphere3_chartsOnto
      contMDiff_const (p1nsCst_discsInCharts As) hc2 hr2 hY2c i x hX.1.1
    rw [e1] at a1
    rw [e2] at b1
    simp only [e1] at a2 a3
    simp only [e2] at b2 b3
    refine ⟨a1.prodMk b1, a2.prodMk b2, ?_⟩
    have hev : ∀ᶠ p : EU 0 × E2 in 𝓝 (x, X), p.2 ∈ B :=
      continuous_snd.continuousAt.preimage_mem_nhds (hBo.mem_nhds hX)
    have h : ContinuousAt (fun p : EU 0 × E2 =>
        (fderiv ℝ (fun X => (p1ng1RAZ hA δ h0 hmono hD H z p.1 X).1) p.2).prod
          (fderiv ℝ (fun X => (p1ng1RAZ hA δ h0 hmono hD H z p.1 X).2) p.2)) (x, X) := by
      have e : ∀ (T : E2 →L[ℝ] E3) (T' : E2 →L[ℝ] E2), T.prod T' =
          (ContinuousLinearMap.inl ℝ E3 E2).comp T + (ContinuousLinearMap.inr ℝ E3 E2).comp T' :=
        fun T T' => by ext v <;> simp
      simp only [e]
      exact (continuousAt_const.clm_comp a3).add (continuousAt_const.clm_comp b3)
    refine h.congr ?_
    filter_upwards [hev] with p hp
    obtain ⟨c1, -⟩ := p1ng1Fam_continuousAt δ h0 hmono sphere3_chartsOnto
      contMDiff_const (p1nsCst_discsInCharts As) hc1 hr1 hY1c i p.1 hp.1.1
    obtain ⟨c2, -⟩ := p1ng1Fam_continuousAt δ h0 hmono sphere3_chartsOnto
      contMDiff_const (p1nsCst_discsInCharts As) hc2 hr2 hY2c i p.1 hp.1.1
    rw [e1] at c1
    rw [e2] at c2
    exact (c1.hasFDerivAt.prodMk c2.hasFDerivAt).fderiv.symm

end Reading

end GWMemoir
