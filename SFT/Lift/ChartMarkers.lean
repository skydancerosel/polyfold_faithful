import SFT.Lift.DecoClass
import SFT.Building.PreUniformizer

/-!
# The markers along a chart

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Sections 2.3, 9 and 15.1. Let `X` be a chart at a building `α₀`, `p` a parameter, `Ψ(p)` the glued building and `[·] : S → S_p` the projection. The free
punctures of `Ψ(p)` are the points `[z]`, `z` a free puncture of `α₀`. Near `z` the map of `Ψ(p)` is `γ(± κ t + m_z(p))` plus a decaying term, where `m_z(p) ∈ ℝ` is a coordinate of the chart. The gluing takes place in other discs; so this holds also if
the component of `z` is a trivial cylinder, glued or not.

* `BuildingDisks.tendsto_mapOf`: the limits of the maps of the space `Z_σ` at a puncture. **`phase_isPullOf`**: the phases of a map and of its composition with an isomorphism differ, modulo `1`, by a constant.
* `ChartData.phaseAt z p = m_z(p)`. **`ChartData.exists_dirForm`**: the limits along the rays at `z`, for the building at the centre and for `Ψ(p)`.
* **`ChartData.decoMap`, `ChartData.transport`**: the bijection `T_p` from the classes of decorations of `α₀` to those of `Ψ(p)`: `z ↦ [z]`, a ray at `z` is rotated by `± (m_z(p) - m_z(p₀))/κ` and mapped by the derivative of the projection.
* **`ChartData.phaseAt_act`**: `m_{f(z)}(f ∗ p) - m_{f(z)}(p₀) = m_z(p) - m_z(p₀)` for automorphisms `f` of `α₀`. **`ChartData.transport_act`**: `T` is equivariant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

/-! ## 1. The limits of the maps at a puncture -/

section Phase

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I I' : Type} [Finite I] [Finite I'] {Y : I → NodalSurface 0}
  {Y' : I' → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {B' : BuildingData H (NodedSurface.sigma Y')}
  {N : ℕ} {δ : WeightSequence J} {hB' : B'.IsBuilding 3 (δ.δ 0).δ} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {𝔅' : BuildingDisks B'} {𝔅 : BuildingDisks B} {L' : BaseLoops B' N} {L : BaseLoops B N}

theorem tendsto_polar_of {X : NodedSurface} {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {q : ℝ → ℝ × ℝ} (hq : Tendsto (fun s => (q s).1) atTop atTop) :
    Tendsto (fun s => X.polar φ (q s)) atTop (𝓝 x) := by
  have h1 : Tendsto (fun s => expPolar (q s)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    simp only [GWMemoir.norm_expPolar]
    refine Real.tendsto_exp_atBot.comp ?_
    exact Tendsto.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]) hq
  have h2 := φ.continuousAt_symm (φ.map_source hφ.1)
  rw [ContinuousAt, hφ.2.1, ← hφ.2.1, φ.left_inv hφ.1, hφ.2.1] at h2
  exact h2.comp h1

/-- **The limit of the `ℝᴺ`-component at a puncture** along `(s, t(s))` with `s → ∞`, `t(s) → τ`. -/
theorem tendsto_mapOf (a : PEnd B) (v : (ZSp δ hB N) 0) {q : ℝ → ℝ × ℝ} (hq : Tendsto (fun s => (q s).1) atTop atTop) {τ : ℝ} (hτ : Tendsto (fun s => (q s).2) atTop (𝓝 τ)) :
    Tendsto (fun s => (mapOf δ 𝔅 L hB v ((NodedSurface.sigma Y).polar (𝔅.chart a.pt) (q s))).2) atTop (𝓝 (L.emb (L.γ a.pt ((a.sgn * covOf B a.pt * τ + a.phase (ZSp.par v) : ℝ) : S¹)))) := by
  have h1 := EndSystem.mem_maps.1 (EndSystem.ev_mem (W := endSystem δ hB) (hℓ := by norm_num) (ZSp.rest v))
  have h2 := (h1.1.tendsto a.pt).comp (tendsto_polar_of (chart_hol (𝔅 := 𝔅) a.pt) hq)
  rw [h1.2.1 a.pt a.pt_mem] at h2
  have h3 : Continuous fun t : S¹ => L.emb (L.γ a.pt t) := continuous_coinduced_dom.2 (L.contDiff hB a.pt_mem).continuous
  have h4 : Tendsto (fun s => L.emb (L.γ a.pt ((a.sgn * covOf B a.pt * (q s).2 + a.phase (ZSp.par v) : ℝ) : S¹))) atTop (𝓝 (L.emb (L.γ a.pt ((a.sgn * covOf B a.pt * τ + a.phase (ZSp.par v) : ℝ) : S¹)))) :=
    (h3.tendsto _).comp (((AddCircle.continuous_mk' 1).tendsto _).comp ((hτ.const_mul _).add_const _))
  have h5 := ((continuous_snd.tendsto (0 : ℝ × RN N)).comp h2).add h4
  rw [Prod.snd_zero, zero_add] at h5
  refine h5.congr' ?_
  filter_upwards [hq.eventually_ge_atTop 1] with s hs
  rw [mapOf_eq, stdMap_polar hB _ a (by linarith), Real.smoothTransition.one_of_one_le hs, one_smul]
  rfl

/-- **The phase of the composition with an isomorphism.** At corresponding free punctures the phases of a map and of its composition with `e` differ, modulo `1`, by a constant, which does not depend on the map. -/
theorem phase_isPullOf {e : (NodedSurface.sigma Y').Iso (NodedSurface.sigma Y)} (h : CombIso e B' B) (hL : L'.emb = L.emb) (z : FreePunct B') :
    ∃ c : ℝ, ∀ (v' : (ZSp δ hB' N) 0) (v : (ZSp δ hB N) 0), IsPullOf e 𝔅' 𝔅 L' L v' v →
      ((((ZSp.par v').2 z).2 : ℝ) : S¹) = ((((ZSp.par v).2 (h.free z)).2 + c : ℝ) : S¹) := by
  obtain ⟨g, hg, -, s₀, hs₀⟩ := ((chart_hol (𝔅 := 𝔅) (e.φ z.1)).comp_iso e).exists_change (chart_hol (𝔅 := 𝔅') z.1)
  obtain ⟨θ, hθ, -⟩ := h.exists_rot hB' L' L
  have hz : z.1 ∈ B'.punct := PEnd.pt_mem (.inr (.inr z))
  refine ⟨PEnd.sgn (B := B') (.inr (.inr z)) * covOf B' z.1 * (g 0).im + θ z.1, fun v' v hv => ?_⟩
  have h1 := tendsto_mapOf (𝔅 := 𝔅') (L := L') (.inr (.inr z)) v' (q := fun s => (s, 0)) tendsto_id (τ := (0 : ℝ)) tendsto_const_nhds
  have hw : Tendsto (fun s : ℝ => g (expPolar (s, 0))) atTop (𝓝 (g 0)) := by
    refine (hg.continuous.tendsto 0).comp (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
    simp only [GWMemoir.norm_expPolar]
    exact Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]) tendsto_id)
  have h2 := tendsto_mapOf (𝔅 := 𝔅) (L := L) (.inr (.inr (h.free z))) v (q := fun s => (s + (g (expPolar (s, 0))).re, 0 + (g (expPolar (s, 0))).im))
    (tendsto_id.atTop_add ((Complex.continuous_re.tendsto _).comp hw)) (((Complex.continuous_im.tendsto _).comp hw).const_add 0)
  obtain ⟨s₁, hs₁⟩ := (chart_hol (𝔅 := 𝔅') z.1).exists_polar_mem (hB'.eventually_punct z.1)
  have h3 := tendsto_nhds_unique (h1.congr' ?_) h2
  · rw [← hL] at h3
    have h5 := L'.embedding.injective h3
    have h6 := h.sgn_pEnd (.inr (.inr z))
    have h7 : covOf B (h.free z).1 = covOf B' z.1 := (perOf_congr (h.orbit _)).2.symm
    obtain ⟨P, γ, -, hγ, h8, -⟩ := L'.exists_rep (z := z.1) fun h => (hB'.orbit_none _).1 h hz
    change L'.γ z.1 _ = L.γ (e.φ z.1) _ at h5
    rw [hθ z.1 hz, h8] at h5
    have h9 := γ.2.inj h5
    rw [← AddCircle.coe_add] at h9
    refine Eq.trans ?_ (h9.trans ?_)
    · congr 1; simp only [PEnd.phase]; ring
    · change PEnd.sgn (.inr (.inr (h.free z))) = _ at h6
      rw [h6]
      change ((PEnd.sgn (B := B') (.inr (.inr z)) * covOf B (h.free z).1 * _ + ((ZSp.par v).2 (h.free z)).2 + θ z.1 : ℝ) : S¹) = _
      rw [h7]; congr 1; ring
  · filter_upwards [eventually_ge_atTop (max s₀ s₁)] with s hs
    have h6 := (hs₁ (s, 0) ((le_max_right _ _).trans hs)).2
    have h7 := (hs₀ (s, 0) ((le_max_left _ _).trans hs)).2.2
    rw [show (PEnd.pt (.inr (.inr z)) : (NodedSurface.sigma Y').S) = z.1 from rfl, hv.1 _ h6.1, h7, e.φ_polar]
    rfl

end Phase

/-! ## 2. The limits along the rays at a free puncture -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- The rotation `v ↦ θ ∗ v` of the tangent space, as a linear map. -/
def NodedSurface.rotL (X : NodedSurface) (x : X.S) (θ : ℝ) : E2 →L[ℝ] E2 := Real.cos (2 * Real.pi * θ) • ContinuousLinearMap.id ℝ E2 + Real.sin (2 * Real.pi * θ) • X.j.J x

@[simp] theorem NodedSurface.rotL_apply (X : NodedSurface) (x : X.S) (θ : ℝ) (v : E2) : X.rotL x θ v = X.rot x θ v := rfl

namespace ChartData

variable (X : ChartData δ)

/-- **The phase** `m_z(p)` of the map of the parameter `p` at the free puncture `z`. -/
def phaseAt (z : FreePunct X.B) (p : X.Sp 0) : ℝ := ((ZSp.par p.1.2.2).2 z).2

theorem continuous_phaseAt (z : FreePunct X.B) : Continuous (X.phaseAt z) := by
  let _ := X.hB.fintypeFree
  have h1 : Continuous (ZSp.par : (ZSp δ X.hB X.N) 0 → NPar X.B) := continuous_fst
  exact continuous_snd.comp ((continuous_apply z).comp (continuous_snd.comp (h1.comp (continuous_snd.comp (continuous_snd.comp continuous_fst)))))

/-- The sign of a free puncture. -/
def sgnAt (z : FreePunct X.B) : ℝ := PEnd.sgn (B := X.B) (.inr (.inr z))

theorem isEndSign_sgnAt (z : FreePunct X.B) : IsEndSign (X.sgnAt z) := PEnd.isEndSign _

variable {X}

/-- The derivative of the projection `y ↦ [y]`. -/
def prD (p : X.Sp 0) (y : (NodedSurface.sigma X.Y).S) : E2 →L[ℝ] E2 := MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y

theorem free_mem_core (p : X.Sp 0) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.mark ∪ X.B.pos) : z ∈ MultiDisks.core X.𝓕.𝔅.𝒟 (gluePar p.1) := X.𝓕.𝔅.free_subset_core _ hz

theorem free_mem_dom (p : X.Sp 0) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.mark ∪ X.B.pos) : z ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1) := MultiDisks.core_subset_dom (free_mem_core p hz)

theorem free_sub {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.neg ∪ X.B.pos) : z ∈ X.B.neg ∪ X.B.mark ∪ X.B.pos := hz.elim (fun h => Or.inl (Or.inl h)) Or.inr

/-- **The limits along the rays at a free puncture** `z` over the orbit `P`: if the ray `v` has the direction `e^{-2πiθ}` in the coordinate at `z`, the limit is `γ(± κ θ + m_z(p₀))` for the building at the centre, and `γ(± κ θ + m_z(p))`
for the image of the ray in `Ψ(p)`, with the same `γ` for all `p`. -/
theorem exists_dirForm [CompactSpace Q] (z : FreePunct X.B) {P : orbits H} (hP : X.B.orbit z.1 = some P) : ∃ γ : EmbeddedLoop E Q, γ ∈ P.1.reps ∧
    ∀ (v : E2) (r θ : ℝ), 0 < r → (NodedSurface.sigma X.Y).dφ (X.𝓕.𝔅.chart z.1) z.1 v = r * Complex.exp (-2 * Real.pi * θ * Complex.I) → ∀ q : Q,
      ((bld X.hB).dom.IsDirLimit (bld X.hB).data.u z.1 v q ↔ q = γ.1 ((X.sgnAt z * P.1.k * θ + X.phaseAt z X.center : ℝ) : S¹)) ∧
      ∀ (p : X.Sp 0) (hp : p ∈ X.O), (glued p hp).dom.IsDirLimit (glued p hp).data.u (pr p z.1) (prD p z.1 v) q ↔ q = γ.1 ((X.sgnAt z * P.1.k * θ + X.phaseAt z p : ℝ) : S¹) := by
  let a : PEnd X.B := .inr (.inr z)
  have hf₀ := isMapWith_self (𝔅 := X.𝓕.𝔅) (L := X.L) X.v₀
  obtain ⟨γ, hγ, h1, h2⟩ := hf₀.endRep_u (hB := X.hB) (u := X.B.u) (fun y hy => (congrArg Prod.snd (X.h₀.1 y hy)).symm) a hP
  refine ⟨γ, hγ, fun v r θ hr hv q => ⟨?_, fun p hp => ?_⟩⟩
  · rw [show (bld X.hB).data.u = X.B.u from rfl, h2.isDirLimit_iff a.isEndSign le_rfl ((δ.δ 0).lt _) (chart_hol (𝔅 := X.𝓕.𝔅) z.1) hr hv, loopRot_apply, ← AddCircle.coe_add]
    rfl
  · have hx := tgtDom_of_mem hp
    have ht : tgt X.hβ X.𝓕.𝔅 X.R X.hB p.1 = p.1 := (mem_O_iff.1 hp).1.2.2.2.1
    have hw := pushV_mem_tgtSet hx ht
    obtain ⟨γ', -, h1', h2'⟩ := (isMapWith_self (𝔅 := X.𝓕.𝔅) (L := X.L) (pushV X.𝓕.𝔅 X.R X.hB p.1.2.2)).endRep_u (hB := X.hB) (u := qOf X.𝓕.𝔅 X.L X.hB (pushV X.𝓕.𝔅 X.R X.hB p.1.2.2)) (fun y hy => emb_qOf hw hy) a hP
    obtain rfl : γ = γ' := Subtype.ext (h1.symm.trans h1')
    obtain ⟨φ', g1, g2, g3⟩ := exists_glued_endRep (X.𝓕.agrees_parO p) hx ht (fun z hz => X.𝓕.agrees_free (X.𝓕.parO p) hz) a (free_mem_core p (free_sub z.2)) h2'
    refine (g3.isDirLimit_iff a.isEndSign le_rfl ((δ.δ 0).lt _) g1 hr ((g2 v).trans hv)).trans ?_
    rw [loopRot_apply, ← AddCircle.coe_add, par_pushV]
    rfl

/-! ## 3. The transport of the decorations -/

variable {bp : orbits H → Q}

theorem isFree_iff {x : (NodedSurface.sigma X.Y).S} : (bld X.hB).IsFree x ↔ x ∈ X.B.neg ∪ X.B.pos := Or.comm

variable (X) in
open Classical in
/-- The angle `± (m_z(p) - m_z(p₀))/κ` by which the rays at `z` are rotated; `0` at the other points. -/
def turn (p : X.Sp 0) (x : (NodedSurface.sigma X.Y).S) : ℝ :=
  if h : x ∈ X.B.neg ∪ X.B.pos then X.sgnAt ⟨x, h⟩ * (X.phaseAt ⟨x, h⟩ p - X.phaseAt ⟨x, h⟩ X.center) / covOf X.B x else 0

theorem turn_eq (p : X.Sp 0) (z : FreePunct X.B) : X.turn p z.1 = X.sgnAt z * (X.phaseAt z p - X.phaseAt z X.center) / covOf X.B z.1 := dif_pos z.2

theorem covOf_eq {x : (NodedSurface.sigma X.Y).S} {P : orbits H} (h : X.B.orbit x = some P) : covOf X.B x = P.1.k := by rw [covOf, h]; rfl

theorem glued_orbit {p : X.Sp 0} (hp : p ∈ X.O) {x : (NodedSurface.sigma X.Y).S} (hx : x ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) : (glued p hp).data.orbit (pr p x) = X.B.orbit x :=
  (isShape_withAngles X.𝓕.𝔅 p.1.2.2).glue_orbit (X.𝓕.agrees_parO p) (X.𝓕.𝔅.free_subset_core _) hx

theorem rotL_bijective (z : FreePunct X.B) (θ : ℝ) : Bijective ((NodedSurface.sigma X.Y).rotL z.1 θ) := by
  have h1 : Injective ((NodedSurface.sigma X.Y).rotL z.1 θ) := (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra h
    exact (chart_hol (𝔅 := X.𝓕.𝔅) z.1).rot_ne h one_pos θ (by rw [one_smul]; exact hv)
  exact ⟨h1, LinearMap.injective_iff_surjective (f := ((NodedSurface.sigma X.Y).rotL z.1 θ : E2 →ₗ[ℝ] E2)) |>.1 h1⟩

variable (bp) in
/-- **The chart carries decorations of the building at the centre to decorations of `Ψ(p)`**: `z ↦ [z]`; the rays are rotated by `± (m_z(p) - m_z(p₀))/κ` and mapped by the derivative of the projection. -/
def decoMap [CompactSpace Q] {p : X.Sp 0} (hp : p ∈ X.O) : Building.DecoMap bp (bld X.hB) (glued p hp) where
  f := pr p
  L x := (prD p x).comp ((NodedSurface.sigma X.Y).rotL x (X.turn p x))
  injFree := (MultiDisks.injOn_core (X.𝓕.agrees_parO p)).mono fun _ hx => free_mem_core p (free_sub (isFree_iff.1 hx))
  injMark := (MultiDisks.injOn_core (X.𝓕.agrees_parO p)).mono fun _ hx => free_mem_core p (Or.inl (Or.inr hx))
  neg := rfl
  pos := rfl
  mark := rfl
  bij x hx := (MultiDisks.D_bijective (X.𝓕.agrees_parO p) (free_mem_dom p (free_sub (isFree_iff.1 hx)))).comp (rotL_bijective ⟨x, isFree_iff.1 hx⟩ _)
  orbit x hx := glued_orbit hp (free_mem_dom p (free_sub (isFree_iff.1 hx)))
  lim x hx P hP v hv := by
    let z : FreePunct X.B := ⟨x, isFree_iff.1 hx⟩
    have hφ := chart_hol (𝔅 := X.𝓕.𝔅) z.1
    obtain ⟨γ, -, h⟩ := exists_dirForm z hP
    obtain ⟨r, hr, θ, h1⟩ := hφ.exists_dir hv
    have h2 : (NodedSurface.sigma X.Y).dφ (X.𝓕.𝔅.chart z.1) z.1 ((NodedSurface.sigma X.Y).rot x (X.turn p x) v) = r * Complex.exp (-2 * Real.pi * ((θ - X.turn p x : ℝ) : ℂ) * Complex.I) := by
      rw [show (NodedSurface.sigma X.Y).rot x (X.turn p x) v = (NodedSurface.sigma X.Y).rot z.1 (X.turn p x) v from rfl, hφ.dφ_rot, h1, mul_left_comm, ← Complex.exp_add]
      congr 2; push_cast; ring
    refine ((h _ r _ hr h2 (bp P)).2 p hp).trans (Iff.trans ?_ (h v r θ hr h1 (bp P)).1.symm)
    have hκ : (P.1.k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := P.1.one_le; omega)
    have hε : X.sgnAt z * X.sgnAt z = 1 := by rcases X.isEndSign_sgnAt z with h | h <;> rw [h] <;> norm_num
    have h3 : X.sgnAt z * P.1.k * (θ - X.turn p x) + X.phaseAt z p = X.sgnAt z * P.1.k * θ + X.phaseAt z X.center := by
      rw [show X.turn p x = X.turn p z.1 from rfl, turn_eq, covOf_eq hP]
      have h4 : X.sgnAt z * P.1.k * (X.sgnAt z * (X.phaseAt z p - X.phaseAt z X.center) / P.1.k) = X.sgnAt z * X.sgnAt z * (X.phaseAt z p - X.phaseAt z X.center) := by field_simp
      rw [mul_sub, h4, hε]; ring
    rw [h3]

variable (bp) in
/-- **The transport `T_p`** of the classes of decorations of the building at the centre to those of `Ψ(p)`. -/
def transport [CompactSpace Q] {p : X.Sp 0} (hp : p ∈ X.O) : Building.DecoClass bp (bld X.hB) ≃ Building.DecoClass bp (glued p hp) := (decoMap bp hp).map

/-! ## 4. Equivariance -/

/-- **The phases under automorphisms**: `m_{f(z)}(f ∗ p) - m_{f(z)}(p₀) = m_z(p) - m_z(p₀)`, in `ℝ` and for all parameters `p`. -/
theorem phaseAt_act (f : X.Aut) (p : X.Sp 0) {z z' : FreePunct X.B} (hz : z'.1 = f.φ.φ z.1) :
    X.phaseAt z' (act f p) - X.phaseAt z' X.center = X.phaseAt z p - X.phaseAt z X.center := by
  let _ := X.hB.fintypeFree
  obtain ⟨h1, h2, h3, -⟩ := (exists_action X.𝓕.𝔅 X.L X.h₀).choose_spec
  set Θ := (exists_action X.𝓕.𝔅 X.L X.h₀).choose
  have hc := f.symm.combIso le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have hz' : hc.free z' = z := Subtype.ext (by change f.symm.φ.φ z'.1 = z.1; rw [hz]; exact NodedSurface.Iso.symm_φ_apply f.φ z.1)
  obtain ⟨c, h4⟩ := phase_isPullOf (𝔅' := X.𝓕.𝔅) (𝔅 := X.𝓕.𝔅) (L' := X.L) (L := X.L) (hB' := X.hB) (hB := X.hB) hc rfl z'
  let m : FreePunct X.B → (ZSp δ X.hB X.N) 0 → ℝ := fun z v => ((ZSp.par v).2 z).2
  have hm : ∀ z, Continuous (m z) := fun z => by
    have h5 : Continuous (ZSp.par : (ZSp δ X.hB X.N) 0 → NPar X.B) := continuous_fst
    exact continuous_snd.comp ((continuous_apply z).comp (continuous_snd.comp h5))
  have h5 : ∀ v, ∃ n : ℤ, m z' (Θ f v) = m z v + c + n := fun v => by
    have h6 := h4 _ _ (h2 f v)
    rw [hz'] at h6
    exact circle_eq_iff.1 h6
  have : PreconnectedSpace ((ZSp δ X.hB X.N) 0) := inferInstance
  have h7 := eq_zero_of_int (f := fun v => (m z' (Θ f v) - m z v) - (m z' X.v₀ - m z X.v₀)) ((((hm z').comp (continuous_of_isScSmooth (h1 f))).sub (hm z)).sub continuous_const) (fun v => by
    obtain ⟨a, ha⟩ := h5 v
    obtain ⟨b, hb⟩ := h5 X.v₀
    rw [h3 f] at hb
    exact ⟨a - b, by rw [ha, hb]; push_cast; ring⟩) (z₀ := X.v₀) (by simp only [h3 f, sub_self]) p.1.2.2
  change m z' (Θ f p.1.2.2) - m z' X.v₀ = m z p.1.2.2 - m z X.v₀
  linarith

theorem turn_act (f : X.Aut) (p : X.Sp 0) (z : FreePunct X.B) : X.turn (act f p) (f.φ.φ z.1) = X.turn p z.1 := by
  have hz : f.φ.φ z.1 ∈ X.B.neg ∪ X.B.pos := z.2.imp (f.mem_neg z.1).2 (f.mem_pos z.1).2
  let z' : FreePunct X.B := ⟨f.φ.φ z.1, hz⟩
  have h1 : X.sgnAt z' = X.sgnAt z := by
    by_cases h : z.1 ∈ X.B.pos
    · exact (if_pos ((f.mem_pos z.1).2 h)).trans (if_pos h).symm
    · exact (if_neg fun h' => h ((f.mem_pos z.1).1 h')).trans (if_neg h).symm
  have h2 : covOf X.B (f.φ.φ z.1) = covOf X.B z.1 := by
    rw [covOf, covOf, show X.B.orbit (f.φ.φ z.1) = X.B.orbit z.1 from f.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt z.1]
  rw [turn_eq p z, turn_eq (act f p) z', phaseAt_act f p (z := z) (z' := z') rfl, h1, h2]

/-- The derivative of the isomorphism `[y] ↦ [f(y)]`. -/
theorem famIso_D (f : X.Aut) {p p' : X.Sp 0} (hp : p ∈ X.O) (hp' : p' ∈ X.O) (e : p' = act f p) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1)) (v : E2) :
    (famIso f hp hp' e).φ.D (pr p y) (prD p y v) = prD p' (f.φ.φ y) (f.φ.D y v) := by
  have hy' : f.φ.φ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p'.1) := by rw [e]; exact (mem_dom_act f hp y).2 hy
  have h1 := mfderiv_comp (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (I'' := 𝓘(ℝ, E2)) y ((famIso f hp hp' e).φ.mdiff (pr p y)) (MultiDisks.mdifferentiableAt_proj (X.𝓕.agrees_parO p) hy)
  have h2 := mfderiv_comp (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (I'' := 𝓘(ℝ, E2)) y (MultiDisks.mdifferentiableAt_proj (X.𝓕.agrees_parO p') hy') (f.φ.mdiff y)
  have h3 : ((famIso f hp hp' e).φ.φ ∘ MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)) =ᶠ[𝓝 y] (MultiDisks.proj X.𝓕.𝔅.𝒟 (gluePar p'.1) (X.𝓕.agrees_parO p') ∘ f.φ.φ) := by
    filter_upwards [MultiDisks.isOpen_dom.mem_nhds hy] with y hy using famIso_pr f hp hp' e hy
  exact congrArg (fun T : E2 →L[ℝ] E2 => T v) (h1.symm.trans (h3.mfderiv_eq.trans h2))

/-- **The transport is equivariant**: for an automorphism `f` of the building at the centre and the isomorphism `F : Ψ(p) → Ψ(f ∗ p)`, `[y] ↦ [f(y)]`, one has `F_* T_p = T_{f ∗ p} f_*`. -/
theorem transport_act [CompactSpace Q] (f : X.Aut) {p p' : X.Sp 0} (hp : p ∈ X.O) (hp' : p' ∈ X.O) (e : p' = act f p) (c : Building.DecoClass bp (bld X.hB)) :
    Building.DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt (famIso f hp hp' e) (transport bp hp c) = transport bp hp' (Building.DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt f c) := by
  refine Building.DecoMap.map_square _ _ _ _ (fun x hx => ?_) (fun x hx v => ⟨1, one_pos, ?_⟩) c
  · refine famIso_pr f hp hp' e (free_mem_dom p ?_)
    rcases hx with h | h
    · exact free_sub (isFree_iff.1 h)
    · exact Or.inl (Or.inr h)
  · have hz := isFree_iff.1 hx
    rw [one_smul]
    refine (famIso_D f hp hp' e (free_mem_dom p (free_sub hz)) _).trans ?_
    refine congrArg (prD p' (f.φ.φ x)) ?_
    subst e
    refine (f.φ.D_rot x _ v).trans ?_
    exact (congrArg (fun θ => (NodedSurface.sigma X.Y).rot (f.φ.φ x) θ (f.φ.D x v)) (turn_act f p ⟨x, hz⟩)).symm

end ChartData

end SFT
