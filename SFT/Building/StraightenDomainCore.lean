import SFT.Building.StraightenDomainForm

/-!
# The embeddings of the core for varying coordinates at the nodal points

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1, Theorem 2.19.

Notation as in `StraightenDomainPre.lean`.  Off the disks `|z_x| < r₀` the maps `ϑ_y : (S, j(v')) → α_{(a, v)}` are given by maps `θ_y` from this part of `S` to `S`: `ϑ_y(p) = [θ_y(p)]`.

* `PreGluing.exists_local_core`: near a point which is not nodal there is a smooth lift, the identity at `(τ₀, 0)`.
* **`PreGluing.exists_core`**: the maps `θ_y`; `θ_y(p)` is smooth in `(y, p)`, holomorphic from `j(v')` to `j(v)`, injective, and the identity for `a = 0`.
* `PreGluing.map_mark`: `ϑ_y` preserves the marked points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

namespace PreGluing

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {O : Set (P × F.𝔡.E)} {hO : IsOpen O} {B : NodalDiscs α.X (P × F.𝔡.E) O} {τ₀ : P} (S : PreGluing F hO B τ₀)

/-- The representatives of `ϑ_y(p)` off the disks `|z_x| ≤ ρ`. -/
def Cand (ρ : ℝ) (y : P × F.Param) (p s : α.X.S) : Prop := s ∈ F.𝒟.dom (F.c .exponential (S.o y)) ∧ F.𝒟.proj (F.c .exponential (S.o y)) s = S.map y p ∧ ∀ x, s ∉ F.𝒟.cdisk x ρ

variable {S} in
/-- They are unique for small gluing constants. -/
theorem Cand.unique {ρ : ℝ} (hρ : 0 < ρ) {y : P × F.Param} (h : S.Good y) (hc : ∀ e, ‖gluingConst (y.2.1 e)‖ < ρ ^ 2) {p s s' : α.X.S} (h1 : S.Cand ρ y p s) (h2 : S.Cand ρ y p s') : s = s' := by
  rcases (proj_eq_iff h1.1 h2.1).1 (h1.2.1.trans h2.2.1.symm) with h3 | ⟨x, h3⟩
  · exact h3
  · exfalso
    have a1 : ρ < ‖F.𝒟.chart x s‖ := not_le.1 fun h => h1.2.2 x ⟨h3.2.1.1, h⟩
    have a2 : ρ < ‖F.𝒟.chart (partner x) s'‖ := not_le.1 fun h => h2.2.2 _ ⟨h3.2.2.1.1, h⟩
    have a3 := congrArg norm h3.2.2.2
    rw [norm_mul, h.o_at] at a3
    have a4 := hc (nodeOf x)
    rw [← a3] at a4
    nlinarith

/-- **A smooth lift near a point which is not nodal**, the identity at `(τ₀, 0)`. -/
theorem exists_local_core {p₀ : α.X.S} (hn : p₀ ∉ nodalPts α.X) : ∃ Φ : (P × F.Param) × α.X.S → α.X.S, Φ ((τ₀, 0), p₀) = p₀ ∧ ∀ᶠ z in 𝓝 (((τ₀, 0), p₀) : (P × F.Param) × α.X.S),
    ContMDiffAt (𝓘(ℝ, P × F.Param).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Φ z ∧ z.2 ∈ B.dom F.𝒟 S.r (S.b z.1) (S.w z.1) ∧
      Φ z ∈ F.𝒟.dom (F.c .exponential (S.o z.1)) ∧ F.𝒟.proj (F.c .exponential (S.o z.1)) (Φ z) = S.map z.1 z.2 := by
  have hg := S.eventually_good
  have hg0 := hg.self_of_nhds
  have hsi := S.eventually_smoothInto
  have h2 : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ContDiffAt ℝ ∞ (fun y => (S.o y).1) y ∧ CoreSmoothAt (inner F.𝒟 S.l) F.𝒟 id (fun y => GluingProfile.exponential.par (S.t y).1)
      (fun y => F.c .exponential (S.o y)) (fun y => S.f (S.t y)) y := by
    filter_upwards [hg, hsi] with y a1 a2 using a1.germ.smooth _ S.t y rfl a2
  have hs : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), SmoothPar id (fun y => GluingProfile.exponential.par (S.t y).1) y := hsi.mono fun y a =>
    SmoothGluingPar.par (θ := id) (t₀ := y) (a := fun y => (S.t y).1) (κ := .exponential) ⟨fun y => (S.t y).1.1, a.par, Eventually.of_forall fun _ => rfl⟩
  have hs' : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), SmoothPar id (fun y => F.c .exponential (S.o y)) y := h2.mono fun y a =>
    SmoothGluingPar.par (θ := id) (t₀ := y) (a := fun y => F.a (S.o y)) (κ := .exponential) ⟨fun y => (S.o y).1.1, contDiffAt_fst.comp y a.1, Eventually.of_forall fun _ => rfl⟩
  have hc := hs.self_of_nhds.continuousAt continuousAt_id
  have hlift := CoreSmoothAt.smoothLiftsAt (h2.mono fun y a => a.2) hc hs'
  set ψ : (P × F.Param) × α.X.S → α.X.S := fun z => B.diffeo F.𝒟 hO (S.w z.1) z.2 with hψ
  have hwO : S.w (τ₀, 0) ∈ O := hg0.good.memW
  have hzero : ∀ x, (GluingProfile.exponential.par (S.t (τ₀, 0)).1).at' x = 0 := fun x => (hg0.par_at x).trans (by rw [show (S.N (τ₀, 0)).1 = 0 from congrArg Prod.fst S.N_zero]; exact gluingConst_zero)
  have hn' : ψ ((τ₀, 0), p₀) ∉ nodalPts α.X := fun h => hn (by
    have a1 : (B.diffeo F.𝒟 hO (S.w (τ₀, 0))).symm (ψ ((τ₀, 0), p₀)) = p₀ := Diffeomorph.symm_apply_apply _ _
    have a2 := (B.diffeo_symm_apply (𝒟 := F.𝒟) (hO := hO) hwO _).trans (B.symm.move_node hwO ⟨_, h⟩)
    have a3 : p₀ = ψ ((τ₀, 0), p₀) := a1.symm.trans a2
    rw [a3]; exact h)
  obtain ⟨Φ, b1, -, b3⟩ := hlift _ (mem_dom_zero hzero (ψ ((τ₀, 0), p₀))) hn'
  have t1 : Tendsto (fun z : (P × F.Param) × α.X.S => z.1) (𝓝 ((τ₀, 0), p₀)) (𝓝 (τ₀, 0)) := continuous_fst.continuousAt
  have sψ : ∀ᶠ z in 𝓝 (((τ₀, 0), p₀) : (P × F.Param) × α.X.S), ContMDiffAt (𝓘(ℝ, P × F.Param).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ ψ z := by
    filter_upwards [t1.eventually S.contDiffAt_w, t1.eventually hg] with z a1 a2
    have a3 : ContMDiffAt (𝓘(ℝ, P × F.Param).prod 𝓘(ℝ, E2)) (𝓘(ℝ, P × F.𝔡.E).prod 𝓘(ℝ, E2)) ∞ (fun z : (P × F.Param) × α.X.S => (S.w z.1, z.2)) z :=
      (ContMDiffAt.comp (I' := 𝓘(ℝ, P × F.Param)) z a1.contMDiffAt contMDiffAt_fst).prodMk contMDiffAt_snd
    exact ContMDiffAt.comp z (g := fun q : (P × F.𝔡.E) × α.X.S => B.diffeo F.𝒟 hO q.1 q.2) (f := fun z : (P × F.Param) × α.X.S => (S.w z.1, z.2)) (B.contMDiffAt_diffeo a2.good.memW z.2) a3
  have t2 : Tendsto (fun z : (P × F.Param) × α.X.S => (z.1, ψ z)) (𝓝 ((τ₀, 0), p₀)) (𝓝 ((τ₀, 0), ψ ((τ₀, 0), p₀))) := t1.prodMk_nhds sψ.self_of_nhds.continuousAt
  have t3 : Tendsto (fun z : (P × F.Param) × α.X.S => (GluingProfile.exponential.par (S.t z.1).1, ψ z)) (𝓝 ((τ₀, 0), p₀)) (𝓝 (GluingProfile.exponential.par (S.t (τ₀, 0)).1, ψ ((τ₀, 0), p₀))) :=
    (hc.tendsto.comp t1).prodMk_nhds sψ.self_of_nhds.continuousAt
  have hall : ∀ᶠ z in 𝓝 (((τ₀, 0), p₀) : (P × F.Param) × α.X.S), ContMDiffAt (𝓘(ℝ, P × F.Param).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun z => Φ (z.1, ψ z)) z ∧ z.2 ∈ B.dom F.𝒟 S.r (S.b z.1) (S.w z.1) ∧
      Φ (z.1, ψ z) ∈ F.𝒟.dom (F.c .exponential (S.o z.1)) ∧ F.𝒟.proj (F.c .exponential (S.o z.1)) (Φ (z.1, ψ z)) = S.map z.1 z.2 := by
    filter_upwards [t2.eventually b1, sψ, t3.eventually (eventually_mem_dom (mem_dom_zero hzero _) hn'), t2.eventually b3, t1.eventually hg] with z a1 a2 a3 a4 a5
    exact ⟨ContMDiffAt.comp z (g := Φ) (f := fun z : (P × F.Param) × α.X.S => (z.1, ψ z)) a1 (contMDiffAt_fst.prodMk a2), a5.mem_dom.1 a3, a4.1, a4.2⟩
  refine ⟨fun z => Φ (z.1, ψ z), ?_, hall⟩
  obtain ⟨-, -, -, a4⟩ := hall.self_of_nhds
  exact (proj_inj_zero (fun x => (hg0.o_at x).trans gluingConst_zero)).1 (a4.trans ((hg0.map_ident rfl).2 p₀))

/-- The gluing constants tend to `0`. -/
theorem eventually_const_lt {ε : ℝ} (hε : 0 < ε) : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ e, ‖gluingConst (y.2.1 e)‖ < ε := eventually_all.2 fun e => by
  have : ContinuousAt (fun y : P × F.Param => ‖gluingConst (y.2.1 e)‖) (τ₀, 0) :=
    ((contDiff_gluingConst.continuous.comp ((continuous_apply e).comp (continuous_fst.comp continuous_snd))).norm).continuousAt
  exact this.eventually (gt_mem_nhds (by change ‖gluingConst 0‖ < ε; rw [gluingConst_zero, norm_zero]; exact hε))

/-- Points off the disks `|z_x| < r₀` are not identified. -/
theorem eventually_not_rel {r₀ : ℝ} (hr₀ : 0 < r₀) : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ x p q, p ∉ F.𝒟.disk x r₀ → q ∉ F.𝒟.disk (partner x) r₀ → ¬ B.Rel F.𝒟 S.r (S.b y) (S.w y) x p q := by
  have hg := S.eventually_good
  have hg0 := hg.self_of_nhds
  refine eventually_all.2 fun x => ?_
  let K : Set (ℂ × ℂ) := (closedBall 0 1 ∩ {z | r₀ ≤ ‖z‖}) ×ˢ (closedBall 0 1 ∩ {z | r₀ ≤ ‖z‖})
  have hK1 : IsCompact (closedBall (0 : ℂ) 1 ∩ {z | r₀ ≤ ‖z‖}) := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hK : IsCompact K := hK1.prod hK1
  have key : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ z ∈ K, (B.Γ x).G (S.w y, z.1) * (B.Γ (partner x)).G (S.w y, z.2) ≠ gluingConst ((S.N y).1 (nodeOf x)) * ((S.l.1 : ℂ) ^ 2)⁻¹ := by
    refine hK.eventually_forall_of_forall_eventually (P := fun y z => (B.Γ x).G (S.w y, z.1) * (B.Γ (partner x)).G (S.w y, z.2) ≠ gluingConst ((S.N y).1 (nodeOf x)) * ((S.l.1 : ℂ) ^ 2)⁻¹) fun z hz => ?_
    have hw : ContinuousAt (fun q : (P × F.Param) × (ℂ × ℂ) => S.w q.1) ((τ₀, 0), z) := ContinuousAt.comp (g := S.w) (f := fun q : (P × F.Param) × (ℂ × ℂ) => q.1) (x := ((τ₀, 0), z)) S.contDiffAt_w.self_of_nhds.continuousAt continuous_fst.continuousAt
    have a1 : ∀ (x : nodalPts α.X) (g : ℂ × ℂ → ℂ), Continuous g → ContinuousAt (fun q : (P × F.Param) × (ℂ × ℂ) => (B.Γ x).G (S.w q.1, g q.2)) ((τ₀, 0), z) := fun x g hc =>
      ContinuousAt.comp (g := (B.Γ x).G) (f := fun q : (P × F.Param) × (ℂ × ℂ) => (S.w q.1, g q.2)) (x := ((τ₀, 0), z)) ((B.Γ x).smooth _ hg0.good.memW _).continuousAt (hw.prodMk (hc.comp continuous_snd).continuousAt)
    have a2 : ContinuousAt (fun q : (P × F.Param) × (ℂ × ℂ) => gluingConst ((S.N q.1).1 (nodeOf x)) * ((S.l.1 : ℂ) ^ 2)⁻¹) ((τ₀, 0), z) := by
      have b1 : ContinuousAt (fun q : (P × F.Param) × (ℂ × ℂ) => S.N q.1) ((τ₀, 0), z) := ContinuousAt.comp (g := S.N) (f := fun q : (P × F.Param) × (ℂ × ℂ) => q.1) (x := ((τ₀, 0), z)) S.smooth.self_of_nhds.continuousAt continuous_fst.continuousAt
      have b2 : Continuous fun o : F.Param => gluingConst (o.1 (nodeOf x)) * ((S.l.1 : ℂ) ^ 2)⁻¹ := (contDiff_gluingConst.continuous.comp ((continuous_apply _).comp continuous_fst)).mul continuous_const
      exact ContinuousAt.comp (g := fun o : F.Param => gluingConst (o.1 (nodeOf x)) * ((S.l.1 : ℂ) ^ 2)⁻¹) (f := fun q : (P × F.Param) × (ℂ × ℂ) => S.N q.1) (x := ((τ₀, 0), z)) b2.continuousAt b1
    have a3 : (B.Γ x).G (S.w (τ₀, 0), z.1) * (B.Γ (partner x)).G (S.w (τ₀, 0), z.2) ≠ gluingConst ((S.N (τ₀, 0)).1 (nodeOf x)) * ((S.l.1 : ℂ) ^ 2)⁻¹ := by
      rw [S.N_zero, show ((0 : F.Param).1 (nodeOf x)) = 0 from rfl, gluingConst_zero, zero_mul]
      exact mul_ne_zero ((B.Γ x).ne_zero _ hg0.good.memW _ (norm_pos_iff.1 (hr₀.trans_le hz.1.2))) ((B.Γ (partner x)).ne_zero _ hg0.good.memW _ (norm_pos_iff.1 (hr₀.trans_le hz.2.2)))
    exact ((a1 x Prod.fst continuous_fst).mul (a1 (partner x) Prod.snd continuous_snd)).ne_iff_eventually_ne a2 |>.1 a3
  filter_upwards [key, hg] with y a1 a2 p q hp hq h
  obtain ⟨-, h2, h3, h4⟩ := h
  have b1 : ∀ {x : nodalPts α.X} {p : α.X.S}, p ∉ F.𝒟.disk x r₀ → p ∈ F.𝒟.disk x 1 → F.𝒟.chart x p ∈ closedBall (0 : ℂ) 1 ∩ {z | r₀ ≤ ‖z‖} := fun hp h => ⟨mem_closedBall_zero_iff.2 h.2.le, not_lt.1 fun h' => hp ⟨h.1, h'⟩⟩
  exact a1 (F.𝒟.chart x p, F.𝒟.chart (partner x) q) ⟨b1 hp h2.1, b1 hq h3.1⟩ (h4.trans (a2.const_b _))

/-- **The embeddings `θ_y` of the core.**  Off the disks `|z_x| < r₀` one has `ϑ_y(p) = [θ(y, p)]`, with a map `θ` which is smooth in `(y, p)`, for all `y` near `(τ₀, 0)`, also where some gluing
parameters are `0`; `θ_y` is injective and holomorphic from `j(v')` to `j(v)`; for `a = 0` it is the identity. -/
theorem exists_core {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ ≤ 1) : ∃ θ : (P × F.Param) × α.X.S → α.X.S,
    (∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ p, (∀ x, p ∉ F.𝒟.disk x r₀) → ContMDiffAt (𝓘(ℝ, P × F.Param).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ (y, p) ∧
      p ∈ B.dom F.𝒟 S.r (S.b y) (S.w y) ∧ θ (y, p) ∈ F.𝒟.dom (F.c .exponential (S.o y)) ∧ F.𝒟.proj (F.c .exponential (S.o y)) (θ (y, p)) = S.map y p ∧ (∀ x, θ (y, p) ∉ F.𝒟.disk x (r₀ / 2)) ∧
      Intertwines (F.𝔡.j (S.N y).2) (F.𝔡.j y.2.2) (fun p => θ (y, p)) p) ∧
    (∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), InjOn (fun p => θ (y, p)) {p | ∀ x, p ∉ F.𝒟.disk x r₀}) ∧
    ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), y.2.1 = 0 → ∀ p, (∀ x, p ∉ F.𝒟.disk x r₀) → θ (y, p) = p := by
  classical
  have hg := S.eventually_good
  have hρ : 0 < r₀ / 2 := by positivity
  let θ : (P × F.Param) × α.X.S → α.X.S := fun z => if h : ∃ s, S.Cand (r₀ / 2) z.1 z.2 s then h.choose else z.2
  have hsm := eventually_const_lt (F := F) (τ₀ := τ₀) (ε := (r₀ / 2) ^ 2) (by positivity)
  have huniq : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ p s, S.Cand (r₀ / 2) y p s → θ (y, p) = s := by
    filter_upwards [hg, hsm] with y a1 a2 p s hs
    have h : ∃ s, S.Cand (r₀ / 2) y p s := ⟨s, hs⟩
    change (if h : ∃ s, S.Cand (r₀ / 2) y p s then h.choose else p) = s
    rw [dif_pos h]
    exact Cand.unique hρ a1 a2 h.choose_spec hs
  let K : Set α.X.S := {p | ∀ x, p ∉ F.𝒟.disk x r₀}
  have hK : IsCompact K := by
    have : K = ⋂ x, (F.𝒟.disk x r₀)ᶜ := by ext p; simp [K]
    rw [this]; exact (isClosed_iInter fun x => (isOpen_disk x r₀).isClosed_compl).isCompact
  have key : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ p ∈ K, ContMDiffAt (𝓘(ℝ, P × F.Param).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ (y, p) ∧ p ∈ B.dom F.𝒟 S.r (S.b y) (S.w y) ∧
      ∀ᶠ p' in 𝓝 p, S.Cand (r₀ / 2) y p' (θ (y, p')) := by
    refine hK.eventually_forall_of_forall_eventually (P := fun y p => ContMDiffAt (𝓘(ℝ, P × F.Param).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ θ (y, p) ∧ p ∈ B.dom F.𝒟 S.r (S.b y) (S.w y) ∧
      ∀ᶠ p' in 𝓝 p, S.Cand (r₀ / 2) y p' (θ (y, p'))) fun p₀ hp₀ => ?_
    have hn : p₀ ∉ nodalPts α.X := fun hn => hp₀ ⟨p₀, hn⟩ (self_mem_disk ⟨p₀, hn⟩ hr₀)
    obtain ⟨Φ, b1, b2⟩ := S.exists_local_core hn
    have b3 : ∀ᶠ z in 𝓝 (((τ₀, 0), p₀) : (P × F.Param) × α.X.S), ∀ x, Φ z ∉ F.𝒟.cdisk x (r₀ / 2) := eventually_all.2 fun x => by
      refine b2.self_of_nhds.1.continuousAt.eventually ((isClosed_cdisk x (by linarith)).isOpen_compl.mem_nhds ?_)
      rw [b1]; exact fun h => hp₀ x (cdisk_subset_disk (by linarith) h)
    have b4 : ∀ᶠ z in 𝓝 (((τ₀, 0), p₀) : (P × F.Param) × α.X.S), S.Cand (r₀ / 2) z.1 z.2 (Φ z) ∧ θ z = Φ z := by
      have t1 : Tendsto (fun z : (P × F.Param) × α.X.S => z.1) (𝓝 ((τ₀, 0), p₀)) (𝓝 (τ₀, 0)) := continuous_fst.continuousAt
      filter_upwards [b2, b3, t1.eventually huniq] with z c1 c2 c3
      have c4 : S.Cand (r₀ / 2) z.1 z.2 (Φ z) := ⟨c1.2.2.1, c1.2.2.2, c2⟩
      exact ⟨c4, c3 _ _ c4⟩
    filter_upwards [b2, b4.eventually_nhds] with z c1 c2
    refine ⟨c1.1.congr_of_eventuallyEq (c2.mono fun z' h => h.2), c1.2.1, ?_⟩
    have c3 : ContinuousAt (fun p' : α.X.S => (z.1, p')) z.2 := by fun_prop
    exact (c3.eventually c2).mono fun p' h => h.2 ▸ h.1
  refine ⟨θ, ?_, ?_, ?_⟩
  · filter_upwards [key, hg] with y a1 a2 p hp
    obtain ⟨b1, b2, b3⟩ := a1 p hp
    have b4 := b3.self_of_nhds
    refine ⟨b1, b2, b4.1, b4.2.1, fun x h => b4.2.2 x (disk_subset_cdisk _ _ h), ?_⟩
    have c1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun p' => θ (y, p')) p := ContMDiffAt.comp (I' := 𝓘(ℝ, P × F.Param).prod 𝓘(ℝ, E2)) p (g := θ) (f := fun p' => (y, p')) b1
      (contMDiffAt_const.prodMk contMDiffAt_id)
    have c2 : Intertwines (F.𝔡.j (S.N y).2) (F.surf .exponential (S.o y)).X.j (fun p' => F.𝒟.proj (F.c .exponential (S.o y)) (θ (y, p'))) p :=
      (a2.intertwines_map b2).congr (b3.mono fun p' h => h.2.1)
    have c3 := intertwines_proj (F.agreesOn (S.o y)) b4.1
    have c4 : (S.o y).1.2 = y.2.2 := congrArg Prod.snd a2.o_val
    rw [← c4]
    exact Intertwines.cancel (χ := F.𝒟.proj (F.c .exponential (S.o y))) c2 c3 (immersive_proj b4.1) (c1.mdifferentiableAt (by simp))
  · filter_upwards [key, hg, S.eventually_not_rel hr₀] with y a1 a2 a3 p hp q hq hpq
    obtain ⟨-, b2, b3⟩ := a1 p hp
    obtain ⟨-, c2, c3⟩ := a1 q hq
    have h1 : S.map y p = S.map y q := b3.self_of_nhds.2.1.symm.trans ((congrArg (F.𝒟.proj (F.c .exponential (S.o y))) hpq).trans c3.self_of_nhds.2.1)
    rcases (a2.map_eq_iff b2 c2).1 h1 with h | ⟨x, h⟩
    · exact h
    · exact absurd h (a3 x p q (hp x) (hq _))
  · filter_upwards [huniq, hg] with y a1 a2 h0 p hp
    refine a1 p p ⟨mem_dom_zero (fun x => (a2.o_at x).trans (by rw [h0]; exact gluingConst_zero)) p, ((a2.map_ident h0).2 p).symm, fun x h => hp x (cdisk_subset_disk (by linarith) h)⟩

/-- **`ϑ_y` preserves the marked points.** -/
theorem map_mark (hα : α.Admissible) : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ m ∈ α.marks, m ∈ B.dom F.𝒟 S.r (S.b y) (S.w y) ∧ S.map y m = F.𝒟.proj (F.c .exponential (S.o y)) m := by
  have hfin : Finite α.marks := hα.finite
  suffices h : ∀ᶠ y in 𝓝 (τ₀, (0 : F.Param)), ∀ m : α.marks, m.1 ∈ B.dom F.𝒟 S.r (S.b y) (S.w y) ∧ S.map y m = F.𝒟.proj (F.c .exponential (S.o y)) m by
    exact h.mono fun y h m hm => h ⟨m, hm⟩
  obtain ⟨θ, h1, -, h3⟩ := S.exists_core one_pos le_rfl
  have hoff : ∀ {q : α.X.S}, q ∉ F.𝒟.union → ∀ x, q ∉ F.𝒟.disk x 1 := fun h x hx => h (SmallDiskStructure.mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
  refine eventually_all.2 fun m => ?_
  have hm : m.1 ∉ F.𝒟.union := fun h => disjoint_left.1 F.off_marks h m.2
  have hθ0 : θ ((τ₀, 0), m.1) = m.1 := h3.self_of_nhds rfl _ (hoff hm)
  have hN : F.𝒟.unionᶜ ∩ (α.marks \ {m.1})ᶜ ∈ 𝓝 (θ ((τ₀, 0), m.1)) := by
    rw [hθ0]
    exact inter_mem (isClosed_union.isOpen_compl.mem_nhds hm) ((((toFinite α.marks).subset sdiff_subset).isClosed).isOpen_compl.mem_nhds fun h => h.2 rfl)
  have hc : ContinuousAt (fun y : P × F.Param => θ (y, m.1)) (τ₀, 0) :=
    ContinuousAt.comp (g := θ) (f := fun y : P × F.Param => (y, m.1)) (h1.self_of_nhds m.1 (hoff hm)).1.continuousAt (by fun_prop)
  filter_upwards [h1, hc.eventually hN, S.eventually_good] with y a1 a2 a3
  obtain ⟨-, b2, b3, b4, -, -⟩ := a1 m.1 (hoff hm)
  refine ⟨b2, ?_⟩
  obtain ⟨χ, hχ⟩ := a3.germ.iso
  have hmO : m.1 ∈ α.marks := m.2
  have c1 : B.diffeo F.𝒟 hO (S.w y) m.1 = (S.t y).2.2 m := by
    have d1 : B.diffeo F.𝒟 hO (S.w y) m.1 = m.1 := (B.diffeo_apply (𝒟 := F.𝒟) (hO := hO) a3.good.memW _).trans (B.move_of_notMem hm)
    have d2 : (S.t y).2.2 = Subtype.val := congrArg (fun t : DomainPar (inner F.𝒟 S.l) α.marks => t.2.2) (discPar_eq a3.good)
    rw [d1, d2]
  have c4 : S.map y m.1 ∈ (F.surf .exponential (S.o y)).P (markLabel α m) := by
    have d1 : (inner F.𝒟 S.l).proj (GluingProfile.exponential.par (S.t y).1) ((S.t y).2.2 m) ∈ (domSurf .exponential (markLabel α) (S.t y)).P (markLabel α m) :=
      mem_image_of_mem _ (mem_image_of_mem _ rfl)
    have d2 := (χ.2 (markLabel α m)).subset (mem_image_of_mem _ d1)
    have d3 : S.map y m.1 = χ.φ ((inner F.𝒟 S.l).proj (GluingProfile.exponential.par (S.t y).1) ((S.t y).2.2 m)) :=
      (congrArg (fun q => S.f (S.t y) ((inner F.𝒟 S.l).proj (GluingProfile.exponential.par (S.t y).1) q)) c1).trans (hχ _).symm
    rw [d3]; exact d2
  obtain ⟨m', hm', c5⟩ := c4
  have hm'' : m' ∈ α.marks := mem_iUnion_of_mem _ hm'
  have c6 : θ (y, m.1) = m' := by
    rcases (proj_eq_iff b3 (F.marks_dom .exponential _ hm'')).1 (b4.trans c5.symm) with h | ⟨x, h⟩
    · exact h
    · exact absurd (SmallDiskStructure.mem_union.2 ⟨x, disk_subset_cdisk _ _ h.2.1⟩) a2.1
  have c7 : m' = m.1 := by
    by_contra hne
    exact a2.2 (c6 ▸ ⟨hm'', hne⟩)
  exact c5.symm.trans (congrArg _ c7)

end PreGluing

end SFT
