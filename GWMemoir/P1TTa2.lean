import GWMemoir.P1TTa1

/-!
# The domain maps of neck data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, Theorem 2.57, and
Lemmas 3.14–3.17 (transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal maps).

Coefficients `κ₁, κ₂, d₊, d₋` of neck maps (`p1ttHyp`) determine two families of Möbius maps of
`S²`, with parameter `κ = (a′, v)`, `c′ = c(a′)`:

* on the main sphere `D_κ(χ⁻¹ z) = χ⁻¹(e^{−2π d₊}(z + κ₁c′)/(1 + κ₂z))` (`p1ttCf`);
* on the ghost sphere `C_κ(χ⁻¹ z) = χ⁻¹(e^{2π d₋}(z + κ₂c′)/(1 + κ₁z))` (`p1ttCg`).

## Main results

* **`p1tt_contMDiffAt_GhT`**: the triples of `z ↦ L(z + q)/(1 + rz)` depend smoothly on `L, q, r`
  where `L ≠ 0`, `1 − qr ≠ 0`; also where some `eᵢ` is sent to `−e₂`;
* `p1ttLa`, **`p1tt_families`**: both families are `C^∞` on the open set `1 − κ₁κ₂c′ ≠ 0`;
* **`p1tt_dom_neck`**: `D_κ` is the main-side neck map on the neck, also over `a′ = 0`;
* **`p1tt_conj`**: `D_κ(c′/z) = c(b)/C_κ(z)`;
* `p1tt_cg_zero`, `p1tt_cf_zero_pt2`, `p1tt_cg_zero_pt2`: over `a′ = 0` the map `C_κ` is the
  dilation `z ↦ e^{2π d₋} z`, and both maps take the value `e₂` only at `e₂`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open GWMemoir.Neck GWMemoir.Neck.Trans257

noncomputable section

namespace GWMemoir

/-! ## 1. The Möbius maps at the points sent to `−e₂` -/

section GhT

variable {L q r : ℂ}

/-- The map `z ↦ L(z + q)/(1 + rz)` through the inversion, at the points with `z + q ≠ 0`. -/
lemma p1tt_mob_ghT_inv (hL : L ≠ 0) (hd : 1 - q * r ≠ 0) {om : ℂ} (hom : om + q ≠ 0) :
    p1Mob (p1ng1GhT L q r) (nodeU_chart.symm om) =
      nodeSaMfd_mob 0 1 1 0 (nodeU_chart.symm ((1 + r * om) / (L * (om + q)))) := by
  by_cases h1 : 1 + r * om = 0
  · have h0 : om ≠ 0 := by
      rintro rfl; rw [mul_zero, add_zero] at h1; exact one_ne_zero h1
    have h2 : om⁻¹ = -r / 1 := by
      rw [div_one, eq_comm, ← sub_eq_zero]
      have : -r - om⁻¹ = -(1 + r * om) / om := by field_simp; ring
      rw [this, h1, neg_zero, zero_div]
    rw [h1, zero_div, nodeSaMfd_mob_pole (nodeSa_chi_symm_ne 0) (by
      rw [nodeSa_chi_chi_symm]; simp), p1ng1GhT, dif_pos ⟨hL, hd⟩, p1nf4_mob_trOf]
    change nodeSaMfd_mob (L * q) L 1 r (nodeSaMfd_mob 0 1 1 0 (nodeU_chart.symm om)) = _
    rw [nodeSaMfd_mob_of (nodeSa_chi_symm_ne om) (by rw [nodeSa_chi_chi_symm]; simpa using h0),
      nodeSa_chi_chi_symm]
    have e1 : nodeSaMfd_F 0 1 1 0 om = om⁻¹ := by simp [nodeSaMfd_F]
    rw [e1, nodeSaMfd_mob_pole (nodeSa_chi_symm_ne _) (by rw [nodeSa_chi_chi_symm, h2])]
  · have hq : (1 + r * om) / (L * (om + q)) ≠ 0 := div_ne_zero h1 (mul_ne_zero hL hom)
    rw [p1ng1_mob_ghT hL hd h1, nodeSaMfd_mob_of (nodeSa_chi_symm_ne _) (by
      rw [nodeSa_chi_chi_symm]; simpa using hq), nodeSa_chi_chi_symm]
    congr 1
    simp only [nodeSaMfd_F, zero_mul, zero_add, one_mul, add_zero]
    field_simp

/-- **`(L, q, r) ↦` the triple of `z ↦ L(z + q)/(1 + rz)` is `C^∞`** along smooth coefficients,
where `L ≠ 0` and `1 − qr ≠ 0`. -/
theorem p1tt_contMDiffAt_GhT {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa]
    {Lf qf rf : Pa → ℂ} {κ : Pa} (hLf : ContDiffAt ℝ ∞ Lf κ) (hqf : ContDiffAt ℝ ∞ qf κ)
    (hrf : ContDiffAt ℝ ∞ rf κ) (hL : Lf κ ≠ 0) (hd : 1 - qf κ * rf κ ≠ 0) :
    ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ (fun κ => p1ng1GhT (Lf κ) (qf κ) (rf κ)) κ := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hLe := hLf.continuousAt.eventually_ne hL
  have hde := (continuousAt_const.sub (hqf.continuousAt.mul hrf.continuousAt)).eventually_ne hd
  have hc : ∀ om : ℂ, ContMDiffAt 𝓘(ℝ, Pa) 𝓘(ℝ, E2) ∞
      (fun κ => p1Mob (p1ng1GhT (Lf κ) (qf κ) (rf κ)) (nodeU_chart.symm om)) κ := fun om => by
    by_cases hom : 1 + rf κ * om = 0
    · have h2 : om + qf κ ≠ 0 := fun h => hd (by
        have : om = -qf κ := by linear_combination h
        rw [this] at hom; linear_combination hom)
      have hF : ContDiffAt ℝ ∞ (fun κ => (1 + rf κ * om) / (Lf κ * (om + qf κ))) κ := by
        simp only [div_eq_mul_inv]
        exact (contDiffAt_const.add (hrf.mul contDiffAt_const)).mul
          ((hLf.mul (contDiffAt_const.add hqf)).inv (mul_ne_zero hL h2))
      have h3 := (nodeSaMfd_mob_smooth p1ts_J_ok.1 p1ts_J_ok.2
        (nodeU_chart.symm ((1 + rf κ * om) / (Lf κ * (om + qf κ))))).1
      refine (h3.comp κ (contMDiff_p1nf4_chiSymm.contMDiffAt.comp κ
        hF.contMDiffAt)).congr_of_eventuallyEq ?_
      filter_upwards [hLe, hde,
        (continuousAt_const.add hqf.continuousAt).eventually_ne h2] with κ' a1 a2 a3
      exact p1tt_mob_ghT_inv a1 a2 a3
    · have hF : ContDiffAt ℝ ∞ (fun κ => Lf κ * ((om + qf κ) / (1 + rf κ * om))) κ := by
        simp only [div_eq_mul_inv]
        exact hLf.mul ((contDiffAt_const.add hqf).mul
          ((contDiffAt_const.add (hrf.mul contDiffAt_const)).inv hom))
      refine (contMDiff_p1nf4_chiSymm.contMDiffAt.comp κ
        hF.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hLe, hde, (continuousAt_const.add
        (hrf.continuousAt.mul continuousAt_const)).eventually_ne hom] with κ' a1 a2 a3
      exact p1ng1_mob_ghT a1 a2 a3
  refine ((hc 1).prodMk ((hc Complex.I).prodMk (hc 0))).congr_of_eventuallyEq
    (Eventually.of_forall fun κ' => ?_)
  have e : ∀ i, p1Pt (p1ng1GhT (Lf κ') (qf κ') (rf κ')) i =
      p1Mob (p1ng1GhT (Lf κ') (qf κ') (rf κ')) (pt i) := fun i => (p1Mob_eval _ i).symm
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (e 0).trans (by rw [← nodeSa_chi_symm_one])
  · exact (e 1).trans (by rw [← nodeSa_chi_symm_I])
  · exact (e 2).trans (by rw [← nodeSa_chi_symm_zero])

end GhT

/-! ## 2. The two families -/

section Fam

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable (k1 k2 dp dm : ℂ × W → ℂ)

/-- **The domain map of the main sphere.** -/
def p1ttCf (κ : ℂ × W) : p1Conf3 :=
  p1ng1GhT (Complex.exp (-2 * Real.pi * dp κ)) (k1 κ * sdnl_cZ κ.1) (k2 κ)

/-- **The domain map of the ghost sphere.** -/
def p1ttCg (κ : ℂ × W) : p1Conf3 :=
  p1ng1GhT (Complex.exp (2 * Real.pi * dm κ)) (k2 κ * sdnl_cZ κ.1) (k1 κ)

/-- The set of parameters with `1 − κ₁κ₂c(a′) ≠ 0`. -/
def p1ttLa : Set (ℂ × W) := {κ | 1 - k1 κ * k2 κ * sdnl_cZ κ.1 ≠ 0}

variable {k1 k2 dp dm}

lemma p1ttLa_f {κ : ℂ × W} (h : κ ∈ p1ttLa k1 k2) : 1 - k1 κ * sdnl_cZ κ.1 * k2 κ ≠ 0 := by
  have h' : 1 - k1 κ * k2 κ * sdnl_cZ κ.1 ≠ 0 := h
  rwa [mul_right_comm] at h'

lemma p1ttLa_g {κ : ℂ × W} (h : κ ∈ p1ttLa k1 k2) : 1 - k2 κ * sdnl_cZ κ.1 * k1 κ ≠ 0 := by
  have h' : 1 - k1 κ * k2 κ * sdnl_cZ κ.1 ≠ 0 := h
  rwa [show k1 κ * k2 κ * sdnl_cZ κ.1 = k2 κ * sdnl_cZ κ.1 * k1 κ by ring] at h'

lemma p1ttLa_zero {κ : ℂ × W} (h : κ.1 = 0) : κ ∈ p1ttLa k1 k2 := by
  change 1 - k1 κ * k2 κ * sdnl_cZ κ.1 ≠ 0
  rw [h, sdnl_cZ_zero, mul_zero, sub_zero]; exact one_ne_zero

/-- **The set of parameters is open and both families are `C^∞` on it.** -/
theorem p1tt_families (h1 : ContDiff ℝ ∞ k1) (h2 : ContDiff ℝ ∞ k2) (hp : ContDiff ℝ ∞ dp)
    (hm : ContDiff ℝ ∞ dm) : IsOpen (p1ttLa k1 k2) ∧
      (∀ κ ∈ p1ttLa k1 k2, ContMDiffAt 𝓘(ℝ, ℂ × W) p1I3 ∞ (p1ttCf k1 k2 dp) κ) ∧
      ∀ κ ∈ p1ttLa k1 k2, ContMDiffAt 𝓘(ℝ, ℂ × W) p1I3 ∞ (p1ttCg k1 k2 dm) κ := by
  have hc : ContDiff ℝ ∞ fun κ : ℂ × W => sdnl_cZ κ.1 := sdnl_contDiff_cZ.comp contDiff_fst
  refine ⟨?_, fun κ hκ => ?_, fun κ hκ => ?_⟩
  · exact isOpen_ne_fun (continuous_const.sub ((h1.continuous.mul h2.continuous).mul hc.continuous))
      continuous_const
  · exact p1tt_contMDiffAt_GhT (ContDiffAt.cexp (contDiffAt_const.mul hp.contDiffAt))
      (h1.mul hc).contDiffAt h2.contDiffAt (Complex.exp_ne_zero _) (p1ttLa_f hκ)
  · exact p1tt_contMDiffAt_GhT (ContDiffAt.cexp (contDiffAt_const.mul hm.contDiffAt))
      (h2.mul hc).contDiffAt h1.contDiffAt (Complex.exp_ne_zero _) (p1ttLa_g hκ)

/-- The main-sphere map in the coordinate `χ`. -/
lemma p1tt_cf_chi {κ : ℂ × W} (hκ : κ ∈ p1ttLa k1 k2) {z : ℂ} (hz : 1 + k2 κ * z ≠ 0) :
    p1Mob (p1ttCf k1 k2 dp κ) (nodeU_chart.symm z) = nodeU_chart.symm
      (Complex.exp (-2 * Real.pi * dp κ) * ((z + k1 κ * sdnl_cZ κ.1) / (1 + k2 κ * z))) :=
  p1ng1_mob_ghT (Complex.exp_ne_zero _) (p1ttLa_f hκ) hz

/-- The ghost-sphere map in the coordinate `χ`. -/
lemma p1tt_cg_chi {κ : ℂ × W} (hκ : κ ∈ p1ttLa k1 k2) {z : ℂ} (hz : 1 + k1 κ * z ≠ 0) :
    p1Mob (p1ttCg k1 k2 dm κ) (nodeU_chart.symm z) = nodeU_chart.symm
      (Complex.exp (2 * Real.pi * dm κ) * ((z + k2 κ * sdnl_cZ κ.1) / (1 + k1 κ * z))) :=
  p1ng1_mob_ghT (Complex.exp_ne_zero _) (p1ttLa_g hκ) hz

/-- **Over `a′ = 0` the ghost-sphere map is a dilation.** -/
lemma p1tt_cg_zero {κ : ℂ × W} (ha : κ.1 = 0) (hk : k1 κ = 0) (z : ℂ) :
    p1Mob (p1ttCg k1 k2 dm κ) (nodeU_chart.symm z) =
      nodeU_chart.symm (Complex.exp (2 * Real.pi * dm κ) * z) := by
  rw [p1tt_cg_chi (p1ttLa_zero ha) (by rw [hk, zero_mul, add_zero]; exact one_ne_zero), ha, hk,
    sdnl_cZ_zero]
  simp

lemma p1tt_cg_zero_pt2 {κ : ℂ × W} (ha : κ.1 = 0) (hk : k1 κ = 0) {y : S2}
    (hy : p1Mob (p1ttCg k1 k2 dm κ) y = pt 2) : y = pt 2 := by
  refine p1Mob_injective (p1ttCg k1 k2 dm κ) (hy.trans ?_)
  rw [← nodeSa_chi_symm_zero, p1tt_cg_zero ha hk, mul_zero]

lemma p1tt_cf_zero_at {κ : ℂ × W} (ha : κ.1 = 0) :
    p1Mob (p1ttCf k1 k2 dp κ) (pt 2) = pt 2 := by
  rw [← nodeSa_chi_symm_zero, p1tt_cf_chi (p1ttLa_zero ha)
    (by rw [mul_zero, add_zero]; exact one_ne_zero), ha, sdnl_cZ_zero]
  simp

lemma p1tt_cf_zero_pt2 {κ : ℂ × W} (ha : κ.1 = 0) {y : S2}
    (hy : p1Mob (p1ttCf k1 k2 dp κ) y = pt 2) : y = pt 2 :=
  p1Mob_injective (p1ttCf k1 k2 dp κ) (hy.trans (p1tt_cf_zero_at ha).symm)

/-- **The main-sphere map is the main-side neck map**, at the points of the neck where the
arguments of the logarithms are small. -/
theorem p1tt_cf_Np {κ : ℂ × W} (hκ : κ ∈ p1ttLa k1 k2) {w : ℂ}
    (h2 : ‖k2 κ * p1ncLfEp w‖ ≤ 1 / 2) (h1 : ‖k1 κ * p1ncLfXv κ.1 w‖ ≤ 1 / 2) :
    p1Mob (p1ttCf k1 k2 dp κ) (nodeU_chart.symm (p1ncLfEp w)) =
      nodeU_chart.symm (p1ncLfEp (p1ncLfNp k1 k2 dp κ w)) := by
  rw [p1tt_cf_chi hκ (p1nc_lf_one_add_ne h2), p1nc_lf_Np_exp h2 h1]

/-- **The two families are conjugate through the gluing identifications**: for `a′ ≠ 0`, `b ≠ 0`
and `c(b) = e^{2π(d₋ − d₊)} c(a′)`, `D_κ(c(a′)/z) = c(b)/C_κ(z)`. -/
theorem p1tt_conj {κ : ℂ × W} (hκ : κ ∈ p1ttLa k1 k2) (ha : κ.1 ≠ 0) {b : ℂ} (hb : b ≠ 0)
    (hcb : sdnl_cZ b = Complex.exp (2 * Real.pi * (dm κ - dp κ)) * sdnl_cZ κ.1) (y : S2) :
    p1Mob (p1ttCf k1 k2 dp κ) (p1ng1Inv (nodeSa_c κ.1) y) =
      p1ng1Inv (nodeSa_c b) (p1Mob (p1ttCg k1 k2 dm κ) y) := by
  have hc'0 : nodeSa_c κ.1 ≠ 0 := nodeSa_c_ne_zero _
  have hc0 : nodeSa_c b ≠ 0 := nodeSa_c_ne_zero _
  have hdet := p1ttLa_g hκ
  rw [sdnl_cZ_eq ha] at hdet
  rw [sdnl_cZ_eq ha, sdnl_cZ_eq hb] at hcb
  have hf := fun z => p1tt_cf_chi (dp := dp) hκ (z := z)
  have hg := fun z => p1tt_cg_chi (dm := dm) hκ (z := z)
  rw [sdnl_cZ_eq ha] at hf hg
  set c' := nodeSa_c κ.1
  set c := nodeSa_c b
  set k := k1 κ
  set k' := k2 κ
  set P := Complex.exp (-2 * Real.pi * dp κ) with hP
  set Q := Complex.exp (2 * Real.pi * dm κ) with hQ
  have hP0 : P ≠ 0 := Complex.exp_ne_zero _
  have hQ0 : Q ≠ 0 := Complex.exp_ne_zero _
  have hc : c = Q * P * c' := by
    rw [hcb, hP, hQ, ← Complex.exp_add]; congr 2; ring
  have hI1 : ∀ b : ℂ, b ≠ 0 → Continuous (nodeSaMfd_mob 0 b 1 0) := fun b hb =>
    (nodeSaMfd_mobD (p := 0) (q := b) (r := 1) (t := 0) one_ne_zero (by simpa using hb)).continuous
  have hI : ∀ b z : ℂ, z ≠ 0 → p1ng1Inv b (nodeU_chart.symm z) = nodeU_chart.symm (b / z) :=
    fun b z hz => by
      rw [p1ng1_inv_of _ (nodeSa_chi_symm_ne _) (by rwa [nodeSa_chi_chi_symm]),
        nodeSa_chi_chi_symm]
  have hlin : {om : ℂ | k * om = -1}.Finite := by
    by_cases hk : k = 0
    · refine finite_empty.subset fun om hom => ?_
      have hom' : k * om = -1 := hom
      rw [hk, zero_mul] at hom'
      exact absurd hom' (by norm_num)
    · refine (finite_singleton (-1 / k)).subset fun om hom => ?_
      rw [mem_singleton_iff, eq_div_iff hk, mul_comm]; exact hom
  refine p1ng1_eq_of_chi (f := fun y => p1Mob (p1ttCf k1 k2 dp κ) (p1ng1Inv c' y))
    (g := fun y => p1ng1Inv c (p1Mob (p1ttCg k1 k2 dm κ) y))
    ((contMDiff_p1Mob_left _).continuous.comp (hI1 _ hc'0))
    ((hI1 _ hc0).comp (contMDiff_p1Mob_left _).continuous)
    (F := ({0} ∪ {om | k * om = -1}) ∪ {-(k' * c')})
    (((finite_singleton _).union hlin).union (finite_singleton _)) (fun om hom => ?_) y
  simp only [mem_union, mem_singleton_iff, mem_setOf_eq, not_or] at hom
  obtain ⟨⟨hom0, hom1⟩, hom2⟩ := hom
  have hr1 : 1 + k * om ≠ 0 := fun e => hom1 (by linear_combination e)
  have hr1' : 1 + om * k ≠ 0 := by rwa [mul_comm om k]
  have hq1 : om + k' * c' ≠ 0 := fun e => hom2 (by linear_combination e)
  have hk2 : 1 + k' * (c' / om) ≠ 0 := fun e => hq1 (by
    have : om + k' * c' = om * (1 + k' * (c' / om)) := by field_simp
    rw [this, e, mul_zero])
  have hm0 : Q * ((om + k' * c') / (1 + k * om)) ≠ 0 := mul_ne_zero hQ0 (div_ne_zero hq1 hr1)
  change p1Mob _ (p1ng1Inv c' (nodeU_chart.symm om)) =
    p1ng1Inv c (p1Mob _ (nodeU_chart.symm om))
  rw [hI _ _ hom0, hf _ hk2, hg _ hr1, hI _ _ hm0, hc]
  congr 1
  have e2 : 1 + k' * (c' / om) = (om + k' * c') / om := by field_simp
  rw [e2]
  field_simp

end Fam

/-! ## 3. The main-sphere map in cylinder coordinates -/

section Neck

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}

/-- The parameters of the domain satisfy `1 − κ₁κ₂c(a′) ≠ 0`. -/
lemma p1tt_mem_La (H : p1ttHyp ε V h b k1 k2 dp dm M) {p : ℂ × W} (hp : p ∈ tr257_dom ε V) :
    p ∈ p1ttLa k1 k2 := by
  by_cases ha : p.1 = 0
  · exact p1ttLa_zero ha
  obtain ⟨b', k1', k2', dp', dm', H', -, e1, e2, -, -⟩ := H.conv hp
  have hlen := p1tt_len_gt H.h_pos.le ha (hp.1.le.trans H.ε_le)
  have hh := H.h_pos
  have := p1nc_lf_det_ne H' hp (z := ((h + 1 : ℝ) : ℂ))
    ⟨by rw [Complex.ofReal_re]; linarith, Or.inr (by rw [Complex.ofReal_re]; linarith)⟩
  rw [e1, e2] at this
  exact this

/-- **The domain map of the main sphere is the inverse neck map on the neck**: for `p` in the
domain and `0 < s` (`s < R(α_h(a′))` if `a′ ≠ 0`), `D_p(y(s + h, t)) = y(N₊(p, s + it + h))`. -/
theorem p1tt_dom_neck (H : p1ttHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) {s : ℝ} (hs : 0 < s)
    (hsR : p.1 = 0 ∨ s < glLength (h257_α h p.1)) (t : ℝ) :
    p1Mob (p1ttCf k1 k2 dp p) (p1ng1Pt (s + h) t) =
      p1ng1Pt (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).1
        (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).2 := by
  set w : ℂ := (s : ℂ) + t * Complex.I + h with hw
  have eL : p1ng1Pt (s + h) t = nodeU_chart.symm (p1ncLfEp w) := by
    rw [p1ng1Pt, p1nez_ep_eq]
    congr 2
    rw [hw]; push_cast; ring
  have eR : p1ng1Pt (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).1
      (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).2 =
        nodeU_chart.symm (p1ncLfEp (p1ncLfNp k1 k2 dp p w)) := by
    rw [p1ng1Pt, p1nez_ep_eq]
    congr 2
    exact Complex.re_add_im _
  rw [eL, eR]
  obtain ⟨b', k1', k2', dp', dm', H', -, e1, e2, e3, -⟩ := H.conv hp
  have hst : w ∈ h257_stripP h p.1 := by
    by_cases ha : p.1 = 0
    · exact p1ng1_strip_zero (x := (s, t)) ha hs
    · exact p1ney_mem_strip (x := (s, t)) H' hp ha ⟨hs, hsR.resolve_left ha⟩
  obtain ⟨s2, s1⟩ := p1nc_lf_Np_small H' hp hst
  rw [e2] at s2
  rw [e1] at s1
  exact p1tt_cf_Np (p1tt_mem_La H hp) (by linarith) (by linarith)

/-- **Witness**: `κ₁ = κ₂ = d₊ = 0`, `d₋ = d` constant with `d > 0` satisfies `p1ttHyp` for all
large heights with some `ε`, and `d₋ ≠ 0` over `a = 0`. -/
theorem p1tt_hyp_witness (d : ℝ) (hd : 0 < d) : ∀ h₁, 3 * d + 1 ≤ h₁ → ∃ ε > 0,
    p1ttHyp ε (Metric.ball (0 : ℂ) 1) h₁ (fun p => p1pm (Complex.exp (2 * Real.pi * d)) p.1)
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => (d : ℂ)) d := by
  intro h₁ hh
  have hpi := Real.pi_pos
  have hh0 : 0 < h₁ := by linarith
  have hdom : ∀ q ∈ tr257_dom (h257_ρ h₁) (Metric.ball (0 : ℂ) 1),
      (Complex.exp (2 * Real.pi * d), q.1) ∈ p1pmDom := by
    intro q hq
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    change ‖Complex.exp (2 * Real.pi * d) * sdnl_cZ q.1‖ < sdnl_η
    by_cases ha : q.1 = 0
    · rw [ha, sdnl_cZ_zero, mul_zero, norm_zero]; exact p1pm_η_pos
    have hlen := p1tt_len_gt hh0.le ha hq.1.le
    rw [norm_mul, p1nc_lf_norm_cZ ha, Complex.norm_exp, ← Real.exp_add, sdnl_η]
    refine Real.exp_lt_exp.2 ?_
    have hre : (2 * (Real.pi : ℂ) * d).re = 2 * Real.pi * d := by simp [Complex.mul_re]
    rw [hre]
    nlinarith
  have hnd : ‖(d : ℂ)‖ = d := by rw [Complex.norm_real, Real.norm_of_nonneg hd.le]
  refine ⟨h257_ρ h₁, h257_ρ_pos hh0.le, ?_⟩
  exact
    { h_pos := hh0
      ε_pos := h257_ρ_pos hh0.le
      ε_le := le_rfl
      isOpen_V := Metric.isOpen_ball
      b_smooth := p1pm_contDiffOn.comp (contDiff_const.prodMk contDiff_fst).contDiffOn hdom
      b_zero := fun v _ => p1pm_zero _
      b_lt := fun q hq => by
        by_cases ha : q.1 = 0
        · simp only [ha, p1pm_zero, norm_zero]; norm_num
        · exact (p1pm_spec (hdom q hq) ha).2.1
      b_ne := fun q hq ha => (p1pm_spec (hdom q hq) ha).1
      k1_smooth := contDiff_const
      k2_smooth := contDiff_const
      dp_smooth := contDiff_const
      dm_smooth := contDiff_const
      cb := fun q hq => by rw [sub_zero]; exact p1pm_cZ (hdom q hq)
      k1_zero := fun _ _ => rfl
      M_nonneg := hd.le
      k1_le := fun _ _ => by rw [norm_zero]; exact hd.le
      k2_le := fun _ _ => by rw [norm_zero]; exact hd.le
      dp_le := fun _ _ => by rw [norm_zero]; exact hd.le
      dm_le := fun _ _ => hnd.le
      small := by
        have h1 := Real.add_one_le_exp (2 * Real.pi * (1 + h₁))
        have hpi3 := Real.pi_gt_three
        have hE : Real.exp (-2 * Real.pi * (1 + h₁)) * Real.exp (2 * Real.pi * (1 + h₁)) = 1 := by
          rw [← Real.exp_add]; simp
        have hEp := Real.exp_pos (-2 * Real.pi * (1 + h₁))
        have key : 8 * d ≤ Real.exp (2 * Real.pi * (1 + h₁)) := by nlinarith
        nlinarith
      big := hh }

end Neck

end GWMemoir
