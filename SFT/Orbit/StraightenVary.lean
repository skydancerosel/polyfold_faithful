import SFT.Orbit.StraightenMap
import SFT.Building.PunctureTransition

/-!
# Maps near a free puncture in a coordinate which varies

The setting is that of Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Definitions 3.5, 3.6.  The space `EndX` of the maps on the punctured disk with an asymptotic
orbit cylinder uses one holomorphic coordinate `z = e^{-2π(s + it)}` of the disk.  Here the disk is moved by a finite-dimensional smooth family of diffeomorphisms `G_w`.

* **`DiscFamily W O`**: a family `G_w`, `w ∈ O ⊂ W`, of maps of the disk, smooth in `(w, z)`, holomorphic near `z = 0`, with `G_w(0) = 0`, and the identity for `s ≤ 4`.
* `discMov Γ w`: the map `G_w` on the half-cylinder `ℝ⁺ × S¹`.
* `exists_chgPar`: the composition with `G_w` in the parameters `(c, m, h)` of an element of `EndX`, locally sc-smooth in `(w, c, m, h)`.
* **`chg Γ w v`**: the element `v ∘ G_w` of `EndX`; **`isScSmoothOn_chg`**: `(w, v) ↦ v ∘ G_w` is sc-smooth.

The weights satisfy `δ_m < 2π`.  This is needed: for `G_w(z) = z exp(U(w, z))` near `0` the difference of `T s + c` and its composition with `G_w` has the order `e^{-2πs}`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

/-! ## 1. Families of diffeomorphisms of the disk -/

section Family

/-- The radius `e^{-2πs}`. -/
def radS (s : ℝ) : ℝ := Real.exp (-2 * Real.pi * s)

lemma radS_le {s s' : ℝ} : radS s ≤ radS s' ↔ s' ≤ s := by
  rw [radS, radS, Real.exp_le_exp]
  constructor <;> intro h <;> nlinarith [Real.pi_pos]

lemma norm_expPolar_radS (p : ℝ × ℝ) : ‖expPolar p‖ = radS p.1 := General.norm_expPolar' p

/-- **A smooth family of maps of the disk**, holomorphic near `0`, with `G_w(0) = 0`, and the identity for `|z| ≥ e^{-8π}`, that is `s ≤ 4`. -/
structure DiscFamily (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (O : Set W) where
  G : W × ℂ → ℂ
  smooth : ∀ w ∈ O, ∀ z, ContDiffAt ℝ ∞ G (w, z)
  holo : ∀ w ∈ O, ∀ᶠ y : W × ℂ in 𝓝 (w, (0 : ℂ)), DifferentiableAt ℂ (fun z => G (y.1, z)) y.2
  zero : ∀ w ∈ O, G (w, 0) = 0
  ne_zero : ∀ w ∈ O, ∀ z, z ≠ 0 → G (w, z) ≠ 0
  imm : ∀ w ∈ O, ∀ z, Function.Injective (fderiv ℝ (fun z => G (w, z)) z)
  eq_self : ∀ w ∈ O, ∀ z, radS 4 ≤ ‖z‖ → G (w, z) = z
  maps : ∀ w ∈ O, ∀ z, ‖z‖ ≤ radS 4 → ‖G (w, z)‖ ≤ radS 4

/-- `(s, t)` as a function of `z = e^{-2π(s + it)}`. -/
def logP (z : ℂ) : ℝ × ℝ := polL (Complex.log z)

lemma expPolar_logP {z : ℂ} (hz : z ≠ 0) : expPolar (logP z) = z := by
  have := expPolar_add_polL 0 (Complex.log z)
  rw [zero_add, Complex.exp_log hz] at this
  exact this.trans (by simp [expPolar])

lemma exists_logP_expPolar (p : ℝ × ℝ) : ∃ n : ℤ, logP (expPolar p) = (p.1, p.2 + n) :=
  eq_add_int_of_expPolar_eq (expPolar_logP (expPolar_ne_zero' p))

/-- A periodic function of `(s, t)` is invariant under integer shifts of `t`. -/
lemma per_shift {E : Type*} {F : ℝ × ℝ → E} (hF : ∀ s t, F (s, t + 1) = F (s, t)) (s t : ℝ) (n : ℤ) : F (s, t + n) = F (s, t) := by
  have hp : Function.Periodic (fun t => F (s, t)) 1 := fun t => hF s t
  simpa using (hp.int_mul n) t

lemma upP_add_int (p : ℝ × ℝ) (n : ℤ) : upP (p.1, p.2 + n) = upP p := Prod.ext rfl (by simp [upP])

lemma upP_logP (p : ℝ × ℝ) : upP (logP (expPolar p)) = upP p := by
  obtain ⟨n, hn⟩ := exists_logP_expPolar p
  rw [hn, upP_add_int]

lemma le_logP {s : ℝ} {z : ℂ} (hz : z ≠ 0) : s ≤ (logP z).1 ↔ ‖z‖ ≤ radS s := by
  conv_rhs => rw [← expPolar_logP hz, norm_expPolar_radS, radS_le]

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set W} (Γ : DiscFamily W O)

/-- The point `z = e^{-2π(s + it)}` of the disk. -/
def discZ (p : HalfP) : ℂ := expPolar (p.1.1, (exists_upP p).choose.2)

lemma discZ_upP {p : ℝ × ℝ} (hp : 0 ≤ p.1) : discZ (upP p) = expPolar p := by
  obtain ⟨h0, h1, h2⟩ := (exists_upP (upP p)).choose_spec
  set q := (exists_upP (upP p)).choose with hq
  have e1 : (upP p).1.1 = p.1 := max_eq_left hp
  have e2 : (q.2 : S1) = (p.2 : S1) := congrArg Prod.snd h1
  rw [discZ, ← hq, e1]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := q.2 - p.2)).1 (by rw [AddCircle.coe_sub, e2, sub_self])
  have e3 : q.2 = p.2 + n := by rw [zsmul_eq_mul, mul_one] at hn; linarith
  rw [e3]
  exact per_shift (F := expPolar) expPolar_add_one p.1 p.2 n

lemma discZ_ne_zero (p : HalfP) : discZ p ≠ 0 := expPolar_ne_zero' _

lemma norm_discZ (p : HalfP) : ‖discZ p‖ = radS p.1.1 := norm_expPolar_radS _

lemma upP_logP_discZ (p : HalfP) : upP (logP (discZ p)) = p := by
  obtain ⟨q, h0, rfl, -⟩ := exists_upP p
  rw [discZ_upP h0, upP_logP]

/-- **The map `G_w` on the half-cylinder.** -/
def discMov (w : W) (p : HalfP) : HalfP := upP (logP (Γ.G (w, discZ p)))

variable {Γ} in
/-- `G_w` is the identity for `s ≤ 4`. -/
lemma discMov_of_le {w : W} (hw : w ∈ O) {p : HalfP} (hp : p.1.1 ≤ 4) : discMov Γ w p = p := by
  rw [discMov, Γ.eq_self w hw _ (by rw [norm_discZ]; exact radS_le.2 hp), upP_logP_discZ]

variable {Γ} in
/-- `G_w` maps `{s ≥ 4}` to itself. -/
lemma le_logP_G {w : W} (hw : w ∈ O) {z : ℂ} (hz : z ≠ 0) (h : ‖z‖ ≤ radS 4) : 4 ≤ (logP (Γ.G (w, z))).1 :=
  (le_logP (Γ.ne_zero w hw z hz)).2 (Γ.maps w hw z h)

end Family

/-! ## 2. The composition in the parameters -/

section Parameters

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {O : Set W}
  (Γ : DiscFamily W O) {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)

include hγ₀ in
/-- **Maps on the disk minus `0` are sc-smooth near every point**, in the coordinate `z`: the map `(T s + c, γ₀(k t + m)) + β(s) h(s, t)`. -/
theorem scAt_disc {X : ScBanach} {U : Set (X 0)} (hU : IsOpen U) {x₀ : X 0} (hx₀ : x₀ ∈ U) {c m : X 0 → ℝ} (hc : IsScSmooth (F := ScBanach.const ℝ) U c)
    (hm : IsScSmooth (F := ScBanach.const ℝ) U m) {h : X 0 → (WeightedOrbit.sc o) 0} (hh : IsScSmooth U h) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ScAt o.δ o.δ_pos.le o.δ_mono (fun x z => stdEnd (fun t : ℝ => γ₀ (t : S1)) o.T (o.k : ℤ) (c x) (m x) (logP z) + cylX (h x) (logP z)) x₀ z₀ := by
  have hd := isScDomain_open (X := X) hU
  have hγ : ContDiff ℝ ∞ fun t : ℝ => γ₀ (t : S1) := contDiff_loop hγ₀
  have hper : ∀ t : ℝ, γ₀ ((t + 1 : ℝ) : S1) = γ₀ (t : S1) := fun t => by rw [coeCircle_add_one]
  have a1 : ScAt o.δ o.δ_pos.le o.δ_mono (fun x z => cylX (h x) (logP z)) x₀ z₀ := by
    refine scAt_of_isScCyl hU (isScCyl_cylX hd hh) (fun x _ => continuous_cylX _) (fun x _ => cylX_per _) hx₀ hz₀ (Eventually.of_forall fun y p hp => ?_)
    rw [← hp]
    obtain ⟨n, hn⟩ := exists_logP_expPolar p
    rw [hn, per_shift (F := cylX (h y.1)) (cylX_per _)]
  obtain ⟨p₀, hp₀⟩ := General.exists_expPolar hz₀
  have hsl : ∀ᶠ w in 𝓝 z₀, w / z₀ ∈ Complex.slitPlane :=
    (continuousAt_id.div_const _).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [hz₀, Complex.one_mem_slitPlane]))
  let L : ℂ → ℝ × ℝ := fun w => p₀ + polL (Complex.log (w / z₀))
  have hL : ∀ᶠ w in 𝓝 z₀, ContDiffAt ℝ ∞ L w := hsl.mono fun w hw => contDiffAt_const.add (polL.contDiff.contDiffAt.comp w
    (((Complex.contDiffAt_log hw).restrict_scalars ℝ).comp w (contDiffAt_id.div_const _)))
  have hS : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (ℝ × ℝ) => stdEnd (fun t : ℝ => γ₀ (t : S1)) o.T (o.k : ℤ) q.1.1 q.1.2 q.2 :=
    ((contDiff_const.mul (by fun_prop)).add (by fun_prop)).prodMk (hγ.comp (by fun_prop))
  have a2 := a1.smooth hU hx₀ (isScSmooth_pairConst hd hc hm) (Φ := fun y : ((ℝ × ℝ) × ℂ) × Tgt N =>
      stdEnd (fun t : ℝ => γ₀ (t : S1)) o.T (o.k : ℤ) y.1.1.1 y.1.1.2 (L y.1.2) + y.2) (by
    have t1 : Tendsto (fun y : ((ℝ × ℝ) × ℂ) × Tgt N => y.1.2) (𝓝 (((c x₀, m x₀), z₀), cylX (h x₀) (logP z₀))) (𝓝 z₀) :=
      (by fun_prop : Continuous fun y : ((ℝ × ℝ) × ℂ) × Tgt N => y.1.2).tendsto (((c x₀, m x₀), z₀), cylX (h x₀) (logP z₀))
    refine (t1.eventually hL).mono fun y hy => ContDiffAt.add ?_ contDiffAt_snd
    have h2 : ContDiffAt ℝ ∞ (fun y : ((ℝ × ℝ) × ℂ) × Tgt N => L y.1.2) y := ContDiffAt.comp (g := L) y hy (by fun_prop)
    have h3 : ContDiffAt ℝ ∞ (fun y : ((ℝ × ℝ) × ℂ) × Tgt N => (y.1.1, L y.1.2)) y := ContDiffAt.prodMk (by fun_prop) h2
    exact hS.contDiffAt.comp y h3)
  refine a2.congr ?_
  filter_upwards [(continuous_snd.tendsto (x₀, z₀)).eventually hsl, (continuous_snd.tendsto (x₀, z₀)).eventually (isOpen_ne.mem_nhds hz₀)] with y h3 h4
  have e : expPolar (L y.2) = y.2 := by
    rw [expPolar_add_polL, Complex.exp_log (Complex.slitPlane_ne_zero h3), hp₀, mul_div_cancel₀ _ hz₀]
  obtain ⟨n, hn⟩ := eq_add_int_of_expPolar_eq ((expPolar_logP h4).trans e.symm)
  refine congrArg (· + _) ?_
  rw [hn]
  refine Prod.ext rfl ?_
  simp only [stdEnd]
  rw [show ((o.k : ℤ) : ℝ) * ((L y.2).2 + n) + m y.1 = ((o.k : ℤ) : ℝ) * (L y.2).2 + m y.1 + (((o.k : ℤ) * n : ℤ) : ℝ) by push_cast; ring,
    periodic_int (γ := fun t : ℝ => γ₀ (t : S1)) hper]

/-- `stdEnd` and `orbQ`. -/
lemma stdEnd_eq_orbQ (γ₀ : S1 → RN N) (c m : ℝ) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    stdEnd (fun t : ℝ => γ₀ (t : S1)) o.T (o.k : ℤ) c m p = orbQ o γ₀ c (m : S1) (upP p).1.1 (upP p).2 := by
  have e1 : (upP p).1.1 = p.1 := max_eq_left hp
  rw [orbQ, e1, stdEnd]
  refine Prod.ext rfl (congrArg γ₀ ?_)
  change ((((o.k : ℤ) : ℝ) * p.2 + m : ℝ) : S1) = o.k • (p.2 : S1) + (m : S1)
  rw [AddCircle.coe_add, ← AddCircle.coe_nsmul, nsmul_eq_mul, Int.cast_natCast]

variable (o W) in
/-- The parameters `(w, c^x, c^y, m, ϑ, h)`. -/
abbrev varSc : ScBanach := (ScBanach.const W).prod (zdSc o)

variable (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

/-- **The composition with `G_w` in the parameters**: for `(w, p)` near `(w₀, p₀)` the map `v ∘ G_w`, `v` with the parameters `p`, has parameters which are an sc-smooth
function of `(w, p)`. -/
theorem exists_chgPar (hO : IsOpen O) (hδ : ∀ m, o.δ m < 2 * Real.pi) (q₀ : (varSc o W) 0) (hq₀ : q₀.1 ∈ O) :
    ∃ (O₁ : Set ((varSc o W) 0)) (g : (varSc o W) 0 → (zdSc o) 0), IsOpen O₁ ∧ q₀ ∈ O₁ ∧ (∀ q ∈ O₁, q.1 ∈ O) ∧
      (scPolyfold (varSc o W)).IsScSmoothOn (scPolyfold (zdSc o)) g O₁ ∧ ∀ q ∈ O₁, ∀ p : HalfP,
        (resX (zdLift hγ₀ x₀ y₀ (g q))).1 (sigmaP x₀ p) = (resX (zdLift hγ₀ x₀ y₀ q.2)).1 (sigmaP x₀ (discMov Γ q.1 p)) := by
  let X : ScBanach := varSc o W
  have hγ : ContDiff ℝ ∞ fun t : ℝ => γ₀ (t : S1) := contDiff_loop hγ₀
  have hper : ∀ t : ℝ, γ₀ ((t + 1 : ℝ) : S1) = γ₀ (t : S1) := fun t => by rw [coeCircle_add_one]
  -- the coordinates
  let U : Set (X 0) := {q | q.1 ∈ O}
  have hU : IsOpen U := hO.preimage continuous_fst
  have hd := isScDomain_open (X := X) hU
  have s1 : IsScSmooth (F := ScBanach.const W) U fun q : X 0 => q.1 := (fstSc _ _).isScSmooth hd
  have s2 : IsScSmooth (F := ScBanach.const W4) U fun q : X 0 => q.2.1 := ((fstSc _ _).comp (sndSc _ _)).isScSmooth hd
  have s3 : IsScSmooth (F := WeightedOrbit.sc o) U fun q : X 0 => q.2.2 := ((sndSc _ _).comp (sndSc _ _)).isScSmooth hd
  have hc : IsScSmooth (F := ScBanach.const ℝ) U fun q : X 0 => q.2.1.1 := isScSmooth_contDiff_comp hd s2 (g := fun a : W4 => a.1) contDiff_fst
  have hm : IsScSmooth (F := ScBanach.const ℝ) U fun q : X 0 => q.2.1.2.2.1 :=
    isScSmooth_contDiff_comp hd s2 (g := fun a : W4 => a.2.2.1) (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have hσ : IsScSmooth (F := ScBanach.const ℝ) U fun _ : X 0 => (0 : ℝ) := isScSmooth_const_val hd (0 : ℝ)
  -- the map on the disk
  let ub : X 0 → ℂ → Tgt N := fun q z => stdEnd (fun t : ℝ => γ₀ (t : S1)) o.T (o.k : ℤ) q.2.1.1 q.2.1.2.2.1 (logP z) + cylX q.2.2 (logP z)
  let v : X 0 → ℂ → Tgt N := fun q z => ub q (Γ.G (q.1, z))
  have hubp : ∀ (q : X 0) (p : ℝ × ℝ), ub q (expPolar p) =
      stdEnd (fun t : ℝ => γ₀ (t : S1)) o.T (o.k : ℤ) q.2.1.1 q.2.1.2.2.1 p + cylX q.2.2 p := fun q p => by
    obtain ⟨n, hn⟩ := exists_logP_expPolar p
    simp only [ub]
    rw [hn, per_shift (F := cylX q.2.2) (cylX_per _)]
    refine congrArg (· + _) (Prod.ext rfl ?_)
    simp only [stdEnd]
    rw [show ((o.k : ℤ) : ℝ) * (p.2 + n) + q.2.1.2.2.1 = ((o.k : ℤ) : ℝ) * p.2 + q.2.1.2.2.1 + (((o.k : ℤ) * n : ℤ) : ℝ) by push_cast; ring,
      periodic_int (γ := fun t : ℝ => γ₀ (t : S1)) hper]
  -- deep in the disk
  have hub : ∀ (q : X 0) (z : ℂ), z ≠ 0 → 4 ≤ (logP z).1 → ub q z = (resX (zdLift hγ₀ x₀ y₀ q.2)).1 (sigmaP x₀ (upP (logP z))) := fun q z hz h4 => by
    simp only [ub]
    rw [resX_zdLift, stdEnd_eq_orbQ γ₀ _ _ (by linarith), cylX_eq _ (by linarith)]
  have hΓs : ∀ z : ℂ, ∀ᶠ y : W × ℂ in 𝓝 (q₀.1, z), ContDiffAt ℝ ∞ Γ.G y := fun z =>
    ((continuous_fst.tendsto (q₀.1, z)).eventually (hO.mem_nhds hq₀)).mono fun y hy => Γ.smooth y.1 hy y.2
  have hvs : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ScAt o.δ o.δ_pos.le o.δ_mono v q₀ z := fun z hz _ =>
    ScAt.comp (F := ub) (scAt_disc hγ₀ hU hq₀ hc hm s3 (Γ.ne_zero _ hq₀ z hz)) hU hq₀ s1 (hΓs z) rfl (Γ.imm _ hq₀ z)
  have hd0 : deriv (fun z => Γ.G (q₀.1, z)) 0 ≠ 0 := by
    have a1 : DifferentiableAt ℂ (fun z => Γ.G (q₀.1, z)) 0 := (Γ.holo _ hq₀).self_of_nhds
    intro h
    have a2 : fderiv ℝ (fun z => Γ.G (q₀.1, z)) 0 1 = 0 := by
      rw [a1.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars', fderiv_apply_one_eq_deriv, h]
    exact one_ne_zero (Γ.imm _ hq₀ 0 (a2.trans (map_zero _).symm))
  obtain ⟨d, dc, dm, dσ, dθ, hdS, T₀, O₂, hO₂, hq₂, hO₂s, key⟩ := exists_freeData (N := N) (X := X) hU hq₀ hc hm hσ s1
    (hΓs 0) (Γ.holo _ hq₀)
    ((hO.eventually_mem hq₀).mono fun w hw => Γ.zero w hw) hd0
  -- the new map near the puncture
  have hd₂ := isScDomain_open (X := X) hO₂
  have hdS₂ : d.SmoothAt O₂ q₀ := ⟨hO₂, hq₂, IsScSmooth.of_subset hd₂ hO₂s hdS.c, IsScSmooth.of_subset hd₂ hO₂s hdS.m, IsScSmooth.of_subset hd₂ hO₂s hdS.θ,
    IsScSmooth.of_subset hd₂ hO₂s hdS.σ, hdS.A, hdS.U, hdS.U_zero⟩
  obtain ⟨O₁, hO₁, hq₁, hO₁s, hc', hm', H, hH, hHv⟩ := exists_freeFamily (N := N) hγ hper o.T (o.k : ℤ) hδ hdS₂ (F := fun q => cylX q.2.2)
    (isScCyl_cylX hd₂ (IsScSmooth.of_subset hd₂ hO₂s s3)) (fun q _ => continuous_cylX _) (fun q _ => cylX_per _)
    (u := fun q p => ub q (expPolar p)) (v := v) (fun q _ p _ => by rw [dc, dm]; exact hubp q p) T₀
    (fun q hq => (key q hq).2 (ub q) (v q) T₀ le_rfl fun p _ => by simp only [neg_zero, tShift, add_zero]; rfl) hvs
  have hd₁ := isScDomain_open (X := X) hO₁
  obtain ⟨h, hh, hhv⟩ := exists_sc_of_cyl hd₁ hH hH (fun x hx => (hHv x hx).1) (fun x hx => (hHv x hx).1) (fun x hx => (hHv x hx).2.1) (fun x hx => (hHv x hx).2.1)
  have hU₁ : ∀ q ∈ O₁, q.1 ∈ O := fun q hq => hO₂s (hO₁s hq)
  -- the parameters
  have hβ := isCutoff_stdCutoff
  let C := keepCut o hβ (depthPar 1)
  let g : X 0 → (zdSc o) 0 := fun q => ((d.c' o.T q, 0, d.m' (o.k : ℤ) q, 0), C 0 q.2.2 + cutQ hβ hγ₀ (2 * 1, q.2.1.1, q.2.1.2.2.1, 0) -
    cutQ hβ hγ₀ (2 * 1, d.c' o.T q, d.m' (o.k : ℤ) q, 0) + (keepX o 0 (h q) - C 0 (h q)))
  refine ⟨O₁, g, hO₁, hq₁, hU₁, ?_, fun q hq p => ?_⟩
  · have r1 : IsScSmooth (F := ScBanach.const W4) O₁ fun q : X 0 => (((2 * 1 : ℝ), q.2.1.1, q.2.1.2.2.1, (0 : ℝ)) : W4) :=
      isScSmooth_contDiff_comp hd₁ (IsScSmooth.of_subset hd₁ hU₁ s2) (g := fun a : W4 => (((2 * 1 : ℝ), a.1, a.2.2.1, (0 : ℝ)) : W4)) (by fun_prop)
    have r2 := isScSmooth_pairConst hd₁ hc' hm'
    have r3 : IsScSmooth (F := ScBanach.const W4) O₁ fun q : X 0 => (((2 * 1 : ℝ), d.c' o.T q, d.m' (o.k : ℤ) q, (0 : ℝ)) : W4) :=
      isScSmooth_contDiff_comp hd₁ r2 (g := fun a : ℝ × ℝ => (((2 * 1 : ℝ), a.1, a.2, (0 : ℝ)) : W4)) (by fun_prop)
    have r4 : IsScSmooth (F := ScBanach.const W4) O₁ fun q : X 0 => ((d.c' o.T q, (0 : ℝ), d.m' (o.k : ℤ) q, (0 : ℝ)) : W4) :=
      isScSmooth_contDiff_comp hd₁ r2 (g := fun a : ℝ × ℝ => ((a.1, (0 : ℝ), a.2, (0 : ℝ)) : W4)) (by fun_prop)
    have t0 := isScSmoothOn_sc hO₁ (IsScSmooth.of_subset hd₁ hU₁ s3)
    have t1 := IsScSmoothOn.comp (isScSmoothMap_op C) t0 (mapsTo_univ _ _)
    have t2 := IsScSmoothOn.comp (isScSmoothMap_cutQ hβ hγ₀) (isScSmoothOn_sc hO₁ r1) (mapsTo_univ _ _)
    have t3 := IsScSmoothOn.comp (isScSmoothMap_cutQ hβ hγ₀) (isScSmoothOn_sc hO₁ r3) (mapsTo_univ _ _)
    have th := isScSmoothOn_sc hO₁ hh
    have t4 := IsScSmoothOn.comp (isScSmoothMap_op (keepX o)) th (mapsTo_univ _ _)
    have t5 := IsScSmoothOn.comp (isScSmoothMap_op C) th (mapsTo_univ _ _)
    exact isScSmoothOn_sc_pair (isScSmoothOn_sc hO₁ r4)
      (isScSmoothOn_sc_add (isScSmoothOn_sc_sub (isScSmoothOn_sc_add t1 t2) t3) (isScSmoothOn_sc_sub t4 t5))
  · obtain ⟨p, hp0, rfl, hp1⟩ := exists_upP p
    have hL1 : (0 : ℝ) < 1 := one_pos
    set c' := d.c' o.T q
    set m' := d.m' (o.k : ℤ) q
    have hw := hU₁ q hq
    have eH : valP (h q) (upP p) = H q p := by
      have := (hhv q hq).1 (clampP p.1) p.2
      rwa [show ((clampP p.1 : Ici (0 : ℝ)) : ℝ) = p.1 from max_eq_left hp0] at this
    -- the value of the left side
    have e1 : (resX (zdLift hγ₀ x₀ y₀ (g q))).1 (sigmaP x₀ (upP p)) = stdCutoff (p.1 - 1 - 2) • (resX (zdLift hγ₀ x₀ y₀ q.2)).1 (sigmaP x₀ (upP p)) +
        (1 - stdCutoff (p.1 - 1 - 2)) • (orbQ o γ₀ c' (m' : S1) (upP p).1.1 (upP p).2 + H q p) := by
      rw [resX_zdLift, resX_zdLift]
      simp only [g, C]
      rw [valP_add, valP_sub, valP_add, valP_sub, valP_keepX, valP_keepCut hβ (depthPar_ne hL1), valP_keepCut hβ (depthPar_ne hL1), valP_cutQ, valP_cutQ,
        glLength_depthPar hL1, eH, ← hp1]
      simp only [mul_div_cancel_left₀ (1 : ℝ) (two_ne_zero' ℝ)]
      module
    have e2 : v q (expPolar p) = orbQ o γ₀ c' (m' : S1) (upP p).1.1 (upP p).2 + H q p := by
      rw [(hHv q hq).2.2 p hp0, stdEnd_eq_orbQ γ₀ _ _ hp0]
    rw [e1, ← e2]
    have hz := expPolar_ne_zero' p
    rcases le_total p.1 4 with h4 | h4
    · -- the region where `G_w` is the identity
      rw [discMov_of_le hw (by rw [← hp1]; exact h4)]
      rcases le_total p.1 2 with h2 | h2
      · rw [hβ.one_of_le _ (by linarith), one_smul, sub_self, zero_smul, add_zero]
      · have e3 : v q (expPolar p) = (resX (zdLift hγ₀ x₀ y₀ q.2)).1 (sigmaP x₀ (upP p)) := by
          simp only [v]
          rw [Γ.eq_self _ hw _ (by rw [norm_expPolar_radS]; exact radS_le.2 h4), hubp, resX_zdLift, stdEnd_eq_orbQ γ₀ _ _ hp0, cylX_eq _ (by linarith)]
        rw [e3]; module
    · rw [hβ.zero_of_ge (by linarith), zero_smul, sub_zero, one_smul, zero_add, discMov, discZ_upP hp0]
      exact hub q _ (Γ.ne_zero _ hw _ hz) (le_logP_G hw hz (by rw [norm_expPolar_radS]; exact radS_le.2 h4))

end Parameters

/-! ## 3. The composition on `EndX` -/

section Change

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {O : Set W}
  (Γ : DiscFamily W O) (x₀ : D.X.Dec)

/-- **The composition `v ∘ G_w`** in the coordinate of the decoration `x₀` (for `w ∈ O`, see `chg_apply`). -/
def chg (w : W) (v : EndX D o) : EndX D o := by
  classical
  exact if h : ∃ v' : EndX D o, ∀ p : HalfP, v'.1 (sigmaP x₀ p) = v.1 (sigmaP x₀ (discMov Γ w p)) then h.choose else v

variable {Γ} (hO : IsOpen O) (hδ : ∀ m, o.δ m < 2 * Real.pi)

include hO hδ in
theorem chg_apply {w : W} (hw : w ∈ O) (v : EndX D o) (p : HalfP) : (chg Γ x₀ w v).1 (sigmaP x₀ p) = v.1 (sigmaP x₀ (discMov Γ w p)) := by
  have h : ∃ v' : EndX D o, ∀ p : HalfP, v'.1 (sigmaP x₀ p) = v.1 (sigmaP x₀ (discMov Γ w p)) := by
    obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
    let y₀ : D.Y.Dec := Classical.arbitrary _
    obtain ⟨p₀, rfl⟩ := exists_endX_eq hγ₀ x₀ y₀ v
    let q₀ : (varSc o W) 0 := (w, p₀)
    obtain ⟨O₁, g, -, hq, -, -, h⟩ := exists_chgPar Γ hγ₀ x₀ y₀ hO hδ q₀ hw
    exact ⟨resX (zdLift hγ₀ x₀ y₀ (g q₀)), fun p => h q₀ hq p⟩
  rw [chg, dif_pos h]; exact h.choose_spec p

include hO hδ in
/-- `v ∘ G_w = v` for `s ≤ 4`. -/
theorem chg_of_le {w : W} (hw : w ∈ O) (v : EndX D o) {p : HalfP} (hp : p.1.1 ≤ 4) : (chg Γ x₀ w v).1 (sigmaP x₀ p) = v.1 (sigmaP x₀ p) := by
  rw [chg_apply x₀ hO hδ hw, discMov_of_le hw hp]

instance instParacompactVaryX : ParacompactSpace ((ScBanach.const W) 0 × EndX D o) := (scPolyfold (ScBanach.const W)).paracompactSpace_prod (endXPolyfold D o)

variable (D) in
include hO hδ in
/-- **`(w, v) ↦ v ∘ G_w` is sc-smooth** as a map `O × EndX → EndX`, for weights `δ_m < 2π`. -/
theorem isScSmoothOn_chg : ((scPolyfold (ScBanach.const W)).prod (endXPolyfold D o)).IsScSmoothOn (endXPolyfold D o)
    (fun q => chg Γ x₀ q.1 q.2) (Prod.fst ⁻¹' O) := by
  obtain ⟨γ₀, hγ₀⟩ := o.nonempty_cls
  let y₀ : D.Y.Dec := Classical.arbitrary _
  refine IsScSmoothOn.of_locally (hO.preimage continuous_fst) fun q₀ hq₀ => ?_
  obtain ⟨U, κ, hu, hκ, hκe⟩ := exists_zdLift_section hγ₀ x₀ y₀ (fillX hγ₀ x₀ y₀ q₀.2)
  obtain ⟨O₁, g, hO₁, hq, hO₁s, hg, hgv⟩ := exists_chgPar Γ hγ₀ x₀ y₀ hO hδ (q₀.1, κ (fillX hγ₀ x₀ y₀ q₀.2)) hq₀
  have a1 : ((scPolyfold (ScBanach.const W)).prod (endXPolyfold D o)).IsScSmoothMap (scPolyfold (ScBanach.const W)) Prod.fst := isScSmoothMap_fst _ _
  have a2 : ((scPolyfold (ScBanach.const W)).prod (endXPolyfold D o)).IsScSmoothMap (zdPolyfold D o) (fun q => fillX hγ₀ x₀ y₀ q.2) :=
    IsScSmoothOn.comp (g := fillX hγ₀ x₀ y₀) (f := Prod.snd) (isScSmoothMap_fillX hγ₀ x₀ y₀) (isScSmoothMap_snd _ _) (mapsTo_univ _ _)
  have hV : IsOpen ((fun q : W × EndX D o => fillX hγ₀ x₀ y₀ q.2) ⁻¹' U) := hκ.isOpen.preimage (continuousOn_univ.1 a2.continuousOn)
  have a3 := IsScSmoothOn.comp hκ (a2.mono hV (subset_univ _)) fun q hq => hq
  have a4 := isScSmoothOn_sc_pair (a1.mono hV (subset_univ _)) a3
  have hV' := a4.continuousOn.isOpen_inter_preimage hV hO₁
  have a5 := IsScSmoothOn.comp hg (a4.mono hV' inter_subset_left) fun q hq => hq.2
  refine ⟨_, hV', ⟨hu, hq⟩, fun q hq => hO₁s _ hq.2, (IsScSmoothOn.comp (IsScSmoothOn.comp isScSmoothMap_resX (isScSmoothMap_zdLift hγ₀ x₀ y₀)
    (mapsTo_univ _ _)) a5 (mapsTo_univ _ _)).congr fun q hq => ?_⟩
  refine endX_ext x₀ fun p => ?_
  rw [chg_apply x₀ hO hδ (hO₁s _ hq.2)]
  refine (hgv _ hq.2 p).trans ?_
  change (resX (zdLift hγ₀ x₀ y₀ (κ (fillX hγ₀ x₀ y₀ q.2)))).1 _ = _
  rw [hκe _ hq.1, resX_fillX]

end Change

end SFT
