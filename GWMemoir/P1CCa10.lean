import GWMemoir.P1CCa9
import GWMemoir.P1MXa8

/-!
# The corner charts near two nodes: the domain maps of the three spheres

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemmas 3.14–3.17 (the
transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal objects), for the corner charts near
the points `a₁ = a₂ = 0`.

The data of the two necks (`GWMemoir.P1CCa2`) are extended to coefficients on the whole parameter
space (`GWMemoir.P1MXa7`); `q = (a₁, (a₂, A, B))` are the parameters, `p1ccSw q = (a₂, (a₁, A, B))`.

* **`P1ccNd`**: coefficients of the two necks which agree near the centre with the functions of
  `GWMemoir.P1CCa2`; **`p1cc_exists_nd`**: they exist;
* **`P1ccNd.domA`**: the main-sphere map of the first neck is `D_A` (`p1mxCA`);
* **`P1ccNd.compat`**: the ghost-sphere map of the first neck and the main-sphere map of the second
  neck are the same map `D_B` of `B`, in the coordinates `χ` and `1/χ`;
* **`P1ccNd.scale`**: `D_A ∘ S_{c₁} = S_{c₁^{new}} ∘ D_B` on the whole sphere;
* **`P1ccNd.base_B`**, **`P1ccNd.base_B'`**, **`P1ccNd.base_C`**: over `a₁ = a₂ = 0` the maps of `B`
  and `C` are the identity.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck

local notation "mI" => Complex.I
local notation "kI" => (1 - Complex.I)

/-- The parameters `(a₂, (c(a₁), A, B))` in which `D_A` is written. -/
def p1ccMx (q : ℂ × p1ccPar) : ℂ × p1ccPar := (q.2.1, (sdnl_cZ q.1, q.2.2))

lemma p1ccMx_contDiff : ContDiff ℝ ∞ p1ccMx :=
  (contDiff_fst.comp contDiff_snd).prodMk
    ((sdnl_contDiff_cZ.comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd))

/-- **The coefficients of the two necks** near `(0, (0, A₀, B₀))`, with the values of
`GWMemoir.P1CCa2` on the open set `N`. -/
structure P1ccNd (AB : ℂ × ℂ) (K1 K2 Dp Dm : ℂ × p1ccPar → ℂ) (M : ℝ) (Vw : Set p1ccPar)
    (L1 L2 Ep Em : ℂ × p1ccPar → ℂ) (M' : ℝ) (Vw' : Set p1ccPar) (N : Set (ℂ × p1ccPar)) :
    Prop where
  co1 : P1mxCoef ((0 : ℂ), AB) (p1ccB p1ccQp1 (p1ccQm1 mI kI)) K1 K2 Dp Dm M Vw
  co2 : P1mxCoef ((0 : ℂ), AB) (p1ccB (p1ccQp2 mI kI) (p1ccQm2 kI)) L1 L2 Ep Em M' Vw'
  isOpen : IsOpen N
  mem : ((0 : ℂ), ((0 : ℂ), AB)) ∈ N
  ok : ∀ q ∈ N, q ∈ p1ccU1 mI kI
  ua : ∀ q ∈ N, p1ccMx q ∈ p1mxUA mI kI
  la1 : ∀ q ∈ N, q ∈ p1ttLa K1 K2
  la2 : ∀ q ∈ N, p1ccSw q ∈ p1ttLa L1 L2
  k1 : ∀ q ∈ N, K1 q = p1ccK11 mI kI q
  k2 : ∀ q ∈ N, K2 q = p1ccK12 q
  dp : ∀ q ∈ N, Complex.exp (-2 * Real.pi * Dp q) = p1ccQp1 q
  dm : ∀ q ∈ N, Complex.exp (2 * Real.pi * Dm q) = p1ccQm1 mI kI q
  l1 : ∀ q ∈ N, L1 (p1ccSw q) = p1ccK21 mI kI (p1ccSw q)
  l2 : ∀ q ∈ N, L2 (p1ccSw q) = p1ccK22 (p1ccSw q)
  ep : ∀ q ∈ N, Complex.exp (-2 * Real.pi * Ep (p1ccSw q)) = p1ccQp2 mI kI (p1ccSw q)
  em : ∀ q ∈ N, Complex.exp (2 * Real.pi * Em (p1ccSw q)) = p1ccQm2 kI (p1ccSw q)

/-- **Such coefficients exist** for `A₀ ≠ 0`. -/
theorem p1cc_exists_nd {AB : ℂ × ℂ} (hA : AB.1 ≠ 0) :
    ∃ K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N,
      P1ccNd AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N := by
  obtain ⟨A₀, B₀⟩ := AB
  obtain ⟨K1, K2, Dp, Dm, M, r, hr, hrU, hC, hv⟩ := p1mx_coef_of_nk (p1cc_nk1 mI kI hA B₀)
  obtain ⟨L1, L2, Ep, Em, M', r', hr', hrU', hC', hv'⟩ := p1mx_coef_of_nk (p1cc_nk2 mI kI hA B₀)
  set q₀ : ℂ × p1ccPar := ((0 : ℂ), ((0 : ℂ), A₀, B₀)) with hq₀
  have o1 := (p1tt_families hC.k1_smooth hC.k2_smooth hC.dp_smooth hC.dm_smooth).1
  have o2 := (p1tt_families hC'.k1_smooth hC'.k2_smooth hC'.dp_smooth hC'.dm_smooth).1
  have cs := p1ccSw_contDiff.continuous
  have hm : p1ccMx q₀ ∈ p1mxUA mI kI := by
    have := p1mx_mem_UA_zero (B := B₀) mI kI (c1 := 0) hA (by simpa using hA)
    change ((0 : ℂ), (sdnl_cZ 0, A₀, B₀)) ∈ _
    rw [sdnl_cZ_zero]; exact this
  refine ⟨K1, K2, Dp, Dm, M, _, L1, L2, Ep, Em, M', _,
    (((ball q₀ r ∩ p1ccSw ⁻¹' ball q₀ r') ∩ p1ccMx ⁻¹' p1mxUA mI kI) ∩ p1ttLa K1 K2) ∩
      p1ccSw ⁻¹' p1ttLa L1 L2, hC, hC', ?_, ?_, fun q hq => hrU hq.1.1.1.1, fun q hq => hq.1.1.2,
    fun q hq => hq.1.2, fun q hq => hq.2, fun q hq => (hv q hq.1.1.1.1).1,
    fun q hq => (hv q hq.1.1.1.1).2.1, fun q hq => (hv q hq.1.1.1.1).2.2.1,
    fun q hq => (hv q hq.1.1.1.1).2.2.2.1, fun q hq => (hv' _ hq.1.1.1.2).1,
    fun q hq => (hv' _ hq.1.1.1.2).2.1, fun q hq => (hv' _ hq.1.1.1.2).2.2.1,
    fun q hq => (hv' _ hq.1.1.1.2).2.2.2.1⟩
  · exact (((isOpen_ball.inter (isOpen_ball.preimage cs)).inter
      ((p1mx_isOpen_UA mI kI).preimage p1ccMx_contDiff.continuous)).inter o1).inter
      (o2.preimage cs)
  · exact ⟨⟨⟨⟨mem_ball_self hr, mem_ball_self hr'⟩, hm⟩, p1ttLa_zero rfl⟩, p1ttLa_zero rfl⟩

namespace P1ccNd

variable {AB : ℂ × ℂ} {K1 K2 Dp Dm : ℂ × p1ccPar → ℂ} {M : ℝ} {Vw : Set p1ccPar}
  {L1 L2 Ep Em : ℂ × p1ccPar → ℂ} {M' : ℝ} {Vw' : Set p1ccPar} {N : Set (ℂ × p1ccPar)}
  (H : P1ccNd AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N) {q : ℂ × p1ccPar} (hq : q ∈ N)

include H hq

/-- **The main-sphere map of the first neck is `D_A`.** -/
theorem domA : p1ttCf K1 K2 Dp q = p1mxCA mI kI (p1ccMx q) := by
  rw [p1ttCf, H.dp q hq, H.k1 q hq, H.k2 q hq]
  refine congrArg₂ (fun a b => p1ng1GhT a b _) rfl ?_
  rw [p1ccK11]
  change _ = (sdnl_cZ q.1 * sdnl_cZ q.2.1) ^ 2 * p1ccS mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1)
    q.2.2.1 q.2.2.2
  ring

/-- **The ghost-sphere map of the first neck** in the coordinate `u = 1/w`, `w` the coordinate of
`D_B`. -/
lemma cg_chi {u : ℂ} (hu : 1 + p1ccK11 mI kI q * u ≠ 0) :
    p1Mob (p1ttCg K1 K2 Dm q) (nodeU_chart.symm u) = nodeU_chart.symm
      (p1ccU mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 *
        (q.2.2.1 * u + q.2.2.2 * sdnl_cZ q.1) /
          ((q.2.2.1 + q.2.2.2 * sdnl_cZ q.1) * (1 + p1ccK11 mI kI q * u))) := by
  have hA := p1ccOk.A_ne (H.ok q hq); have hF := p1ccOk.F_ne (H.ok q hq)
  rw [p1tt_cg_chi (H.la1 q hq) (by rw [H.k1 q hq]; exact hu), H.dm q hq, H.k1 q hq, H.k2 q hq]
  congr 1
  rw [p1ccQm1, p1ccK12]
  generalize 1 + p1ccK11 mI kI q * u = X at hu ⊢
  generalize p1ccU mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 = Y
  field_simp

/-- **The main-sphere map of the second neck is `D_B`.** -/
lemma cf_chi {w : ℂ} (hw : q.2.2.1 + q.2.2.2 * sdnl_cZ q.1 * w ≠ 0) :
    p1Mob (p1ttCf L1 L2 Ep (p1ccSw q)) (nodeU_chart.symm w) = nodeU_chart.symm
      (p1ccDB mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 w) := by
  have h := p1mx_domB (m := mI) (k := kI) (q := p1ccMx q) (H.ua q hq).1
    (K1 := fun _ => L1 (p1ccSw q)) (K2 := fun _ => L2 (p1ccSw q)) (Dp := fun _ => Ep (p1ccSw q))
    (H.l1 q hq) (H.l2 q hq) (H.ep q hq) (H.la2 q hq) hw
  exact h

/-- **The two necks give the same map of `B`**: `D_B` in the coordinates `χ` and `1/χ`. -/
theorem compat (y : S2) :
    p1Mob (p1ttCf L1 L2 Ep (p1ccSw q)) (gwIso_R y) =
      gwIso_R (p1Mob (p1ttCg K1 K2 Dm q) y) := by
  have hA := p1ccOk.A_ne (H.ok q hq); have hF := p1ccOk.F_ne (H.ok q hq)
  have hU := p1ccOk.U_ne (H.ok q hq)
  refine p1mx_eq_of_chi ((p1mx_continuous_mob _).comp gwIso_R.continuous)
    (gwIso_R.continuous.comp (p1mx_continuous_mob _))
    (F := (({0} ∪ {u | q.2.2.2 * sdnl_cZ q.1 + q.2.2.1 * u = 0}) ∪
      {u | 1 + p1ccK11 mI kI q * u = 0})) ?_ (fun u hu => ?_) y
  · refine ((finite_singleton _).union ?_).union (p1mx_finite_lin _ one_ne_zero)
    refine (finite_singleton (-(q.2.2.2 * sdnl_cZ q.1) / q.2.2.1)).subset fun u hu => ?_
    have hu' : q.2.2.2 * sdnl_cZ q.1 + q.2.2.1 * u = 0 := hu
    rw [mem_singleton_iff, eq_div_iff hA]; linear_combination hu'
  · simp only [mem_union, mem_singleton_iff, Set.mem_ofPred_eq, not_or] at hu
    obtain ⟨⟨hu0, hu1⟩, hu2⟩ := hu
    have hw : q.2.2.1 + q.2.2.2 * sdnl_cZ q.1 * u⁻¹ ≠ 0 := fun e => hu1 (by
      have : q.2.2.2 * sdnl_cZ q.1 + q.2.2.1 * u =
        u * (q.2.2.1 + q.2.2.2 * sdnl_cZ q.1 * u⁻¹) := by field_simp; ring
      rw [this, e, mul_zero])
    have hu1' : q.2.2.1 * u + q.2.2.2 * sdnl_cZ q.1 ≠ 0 := by rwa [add_comm]
    simp only [Function.comp_apply]
    rw [p1cg_R_chi hu0, H.cf_chi hq hw, H.cg_chi hq hu2, p1cg_R_chi
      (div_ne_zero (mul_ne_zero hU hu1') (mul_ne_zero hF hu2))]
    congr 1
    have e1 : u⁻¹ + sdnl_cZ q.1 * sdnl_cZ q.2.1 ^ 2 * p1ccS mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1)
        q.2.2.1 q.2.2.2 = (1 + p1ccK11 mI kI q * u) / u := by
      rw [p1ccK11]; field_simp
    have e2 : q.2.2.1 + q.2.2.2 * sdnl_cZ q.1 * u⁻¹ =
        (q.2.2.1 * u + q.2.2.2 * sdnl_cZ q.1) / u := by field_simp
    rw [p1ccDB, e1, e2]
    generalize 1 + p1ccK11 mI kI q * u = X at hu2 ⊢
    generalize p1ccU mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 = Y at hU ⊢
    generalize q.2.2.1 * u + q.2.2.2 * sdnl_cZ q.1 = Z at hu1' ⊢
    field_simp

/-- **`D_A ∘ S_{c₁} = S_{c₁^{new}} ∘ D_B`** on the sphere, for `a₁ ≠ 0`. -/
theorem scale (ha : q.1 ≠ 0) {d : ℂ} (hd : d ≠ 0)
    (hdc : p1ccC1 mI kI (sdnl_cZ q.1) (sdnl_cZ q.2.1) q.2.2.1 q.2.2.2 = d) (y : S2) :
    p1Mob (p1ttCf K1 K2 Dp q) (sdlJ_scale (sdnl_cZ q.1)
        (fun h => ha (p1pm_cZ_eq_zero.1 h)) y) =
      sdlJ_scale d hd (p1Mob (p1ttCf L1 L2 Ep (p1ccSw q)) y) := by
  rw [H.domA hq]
  exact p1mx_CA_scale (q := p1ccMx q) (H.ua q hq) (K1 := fun _ => L1 (p1ccSw q))
    (K2 := fun _ => L2 (p1ccSw q)) (Dp := fun _ => Ep (p1ccSw q))
    (H.l1 q hq) (H.l2 q hq) (H.ep q hq) (H.la2 q hq) (fun h => ha (p1pm_cZ_eq_zero.1 h)) hd hdc y

/-- **Over `a₁ = 0` the map of `B` is the identity**, in the coordinates of the second neck. -/
theorem base_B' (h0 : q.1 = 0) (y : S2) : p1Mob (p1ttCf L1 L2 Ep (p1ccSw q)) y = y := by
  have hA := p1ccOk.A_ne (H.ok q hq)
  refine p1mx_eq_of_chi (g := id) (p1mx_continuous_mob _) continuous_id (F := ∅) finite_empty
    (fun w _ => ?_) y
  rw [H.cf_chi hq (by rw [h0, sdnl_cZ_zero]; simpa using hA), h0, sdnl_cZ_zero,
    p1cc_DB_zero hA]
  rfl

/-- **Over `a₁ = 0` the map of `B` is the identity**, in the coordinates of the first neck. -/
theorem base_B (h0 : q.1 = 0) (y : S2) : p1Mob (p1ttCg K1 K2 Dm q) y = y := by
  have h := H.compat hq y
  rw [H.base_B' hq h0] at h
  exact (gwIso_R.injective h).symm

/-- **Over `a₁ = 0` or `a₂ = 0` the map of `C` is the identity.** -/
theorem base_C (h0 : sdnl_cZ q.1 * sdnl_cZ q.2.1 = 0) (y : S2) :
    p1Mob (p1ttCg L1 L2 Em (p1ccSw q)) y = y := by
  have hA := p1ccOk.A_ne (H.ok q hq)
  refine p1mx_eq_of_chi (g := id) (p1mx_continuous_mob _) continuous_id (F := ∅) finite_empty
    (fun w _ => ?_) y
  have h := p1mx_domC (m := mI) (k := kI) (q := p1ccMx q) (H.ua q hq).1
    (K1 := fun _ => L1 (p1ccSw q)) (K2 := fun _ => L2 (p1ccSw q)) (Dm := fun _ => Em (p1ccSw q))
    (H.l1 q hq) (H.l2 q hq) (H.em q hq) (H.la2 q hq) (t := w) (by
      change 1 + sdnl_cZ q.1 * sdnl_cZ q.2.1 * _ * w ≠ 0
      rw [h0, zero_mul, zero_mul, add_zero]; exact one_ne_zero)
  exact h.trans (congrArg nodeU_chart.symm (p1cc_DC_zero hA h0 w))

/-- **Over `a₁ = 0` or `a₂ = 0` the map of `A` is `y ↦ y/(A + By)`.** -/
theorem base_A (h0 : sdnl_cZ q.1 * sdnl_cZ q.2.1 = 0) {y : ℂ}
    (hy : q.2.2.1 + q.2.2.2 * y ≠ 0) :
    p1Mob (p1ttCf K1 K2 Dp q) (nodeU_chart.symm y) =
      nodeU_chart.symm (y / (q.2.2.1 + q.2.2.2 * y)) := by
  rw [H.domA hq]
  refine (p1mx_domA (H.ua q hq) hy).trans (congrArg nodeU_chart.symm ?_)
  exact p1cc_DA_zero h0 y

end P1ccNd

end GWMemoir
