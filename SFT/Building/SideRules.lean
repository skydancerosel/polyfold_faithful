import SFT.Building.SideTransport

/-!
# The operators which transport forms along a family of maps between parts of glued surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 11.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, the proof of
Proposition 3.39; blueprint for the consistent perturbations, D1.7 (κ4).

* `SideFam`: a family of glued surfaces and of maps `m_t` between parts of them, in the parameters `(θ, a, a', v, v')`.
* `SideFam.IsSmoothAt μ t₀`: near the points of the support of the cut-off `μ` the maps have smooth representatives; at the nodal points with parameter `0` they have the normal form
  `z ↦ z exp(A(θ) + U(θ, z, c'/z))`, and `μ = 1` there.  Free punctures are not in the support of `μ`.
* `isLocalRule_core`, `isLocalRule_neck`, `isLocalRule_all`: the local rules.
* **`SideFam.IsSmoothAt.exists_operator`**: operators `B(θ, a, a', v, v')`, sc-smooth for both filtrations, such that `B(…) η` has at the points with `s < R'/2 + 1` the values of `μ · m_t^* η`, for all `t` near `t₀`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

open NodedSurface EndSystem

variable {S S' : NodedSurface} {W : EndSystem S} {W' : EndSystem S'} {I I' : Type} [Fintype I] [Fintype I'] {N : W.Necks I} {N' : W'.Necks I'}

variable (N N') in
/-- **A family of maps between parts of glued surfaces**, `t ∈ T`, with parameters `θ(t) ∈ P` and complex structures `𝔨(v(t))`, `𝔨'(v'(t))` on the surfaces before gluing. -/
structure SideFam (T P V V' : Type*) where
  𝔊 : T → NeckSide N
  𝔊' : T → NeckSide N'
  𝔪 : ∀ t, SideMap (𝔊 t) (𝔊' t)
  θ : T → P
  v : T → V
  v' : T → V'
  𝔨 : V → AlmostComplexStructure E2 S.S
  𝔨' : V' → AlmostComplexStructure E2 S'.S
  hκ : ∀ t, (𝔊 t).κ = 𝔨 (v t)
  hκ' : ∀ t, (𝔊' t).κ = 𝔨' (v' t)

/-- The space of the parameters `((θ, a), (a', (v, v')))`. -/
abbrev SidePar (I I' P V V' : Type) : Type := (P × (I → ℂ)) × ((I' → ℂ) × (V × V'))

namespace SideFam

variable {T : Type*} [TopologicalSpace T] {P V V' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] (Φ : SideFam N N' T P V V')

/-- The parameters of `t`. -/
def pars (t : T) : SidePar I I' P V V' := ((Φ.θ t, (Φ.𝔊 t).a), ((Φ.𝔊' t).a, (Φ.v t, Φ.v' t)))

/-- **The hypotheses on the family** near `t₀` and near the support of the cut-off `μ`. -/
structure IsSmoothAt (μ : S'.S → ℝ) (t₀ : T) : Prop where
  cont : ContinuousAt Φ.pars t₀
  smooth : ∀ᶠ v in 𝓝 (Φ.v t₀), SmoothJ Φ.𝔨 v
  smooth' : ∀ᶠ v in 𝓝 (Φ.v' t₀), SmoothJ Φ.𝔨' v ∧ ∀ y, Injective (shiftJ S'.j (Φ.𝔨' v) y)
  cutoff : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ μ
  supp : ∀ y ∈ W'.pts, y ∈ tsupport μ → ∃ q', N'.pt q' = y
  core : ∀ y₀ ∈ tsupport μ, y₀ ∈ (Φ.𝔊' t₀).dom → y₀ ∉ W'.pts → ∃ G : P × S'.S → S.S, (∀ᶠ q in 𝓝 (Φ.θ t₀, y₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G q) ∧
    ∀ᶠ z in 𝓝 (t₀, y₀), G (Φ.θ z.1, z.2) ∈ (Φ.𝔊 z.1).dom ∧ (Φ.𝔪 z.1).Rel (G (Φ.θ z.1, z.2)) z.2
  node : ∀ q', N'.pt q' ∈ tsupport μ → (Φ.𝔊' t₀).a q'.1 = 0 → (∀ᶠ y in 𝓝 (N'.pt q'), μ y = 1) ∧
    ∃ (q : I × Bool) (A Bf : P → ℂ) (U : P × (ℂ × ℂ) → ℂ) (ρ : ℝ), 0 < ρ ∧ ρ < 1 ∧ (∀ᶠ w in 𝓝 (Φ.θ t₀), ContDiffAt ℝ ∞ A w) ∧ (∀ᶠ w in 𝓝 (Φ.θ t₀), ContDiffAt ℝ ∞ Bf w) ∧
      (∀ᶠ z in 𝓝 (Φ.θ t₀, (0 : ℂ × ℂ)), ContDiffAt ℝ ∞ U z) ∧ (∀ w, U (w, 0) = 0) ∧ (Φ.𝔊 t₀).a q.1 = 0 ∧ (Φ.𝔪 t₀).Rel (N.pt q) (N'.pt q') ∧
      ∀ᶠ t in 𝓝 t₀, gluingConst ((Φ.𝔊 t).a q.1) = gluingConst ((Φ.𝔊' t).a q'.1) * Complex.exp (Bf (Φ.θ t)) ∧
        ∀ z : ℂ, ‖z‖ < ρ → (gluingConst ((Φ.𝔊' t).a q'.1) ≠ 0 → ‖gluingConst ((Φ.𝔊' t).a q'.1)‖ / ρ < ‖z‖) →
          (Φ.𝔪 t).Rel ((N.φ q).symm (neckFactor A U (Φ.θ t) (gluingConst ((Φ.𝔊' t).a q'.1)) z)) ((N'.φ q').symm z)

variable {Φ} {μ : S'.S → ℝ} {t₀ : T} (h : Φ.IsSmoothAt μ t₀)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

namespace IsSmoothAt

include h in
/-- **Representatives with `s < R/2 + 1`.** -/
theorem exists_midRep {y₀ : S'.S} (hs : y₀ ∈ tsupport μ) (hy : y₀ ∈ (Φ.𝔊' t₀).dom) (hw : y₀ ∉ W'.pts) :
    ∃ G : (P × (I → ℂ)) × S'.S → S.S, (∀ᶠ q in 𝓝 ((Φ.θ t₀, (Φ.𝔊 t₀).a), y₀), ContMDiffAt (𝓘(ℝ, P × (I → ℂ)).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G q) ∧
      ∀ᶠ z in 𝓝 (t₀, y₀), G ((Φ.θ z.1, (Φ.𝔊 z.1).a), z.2) ∈ (Φ.𝔊 z.1).mid ∧ (Φ.𝔪 z.1).Rel (G ((Φ.θ z.1, (Φ.𝔊 z.1).a), z.2)) z.2 := by
  obtain ⟨f, f1, f2⟩ := h.core y₀ hs hy hw
  have cθ : ContinuousAt Φ.θ t₀ := (continuous_fst.comp continuous_fst).continuousAt.comp h.cont
  have ca : ContinuousAt (fun t => (Φ.𝔊 t).a) t₀ := (continuous_snd.comp continuous_fst).continuousAt.comp h.cont
  have g0 := f2.self_of_nhds
  have hn : f (Φ.θ t₀, y₀) ∉ W.pts := fun e => hw ((g0.2.pts_iff g0.1 hy).1 e)
  obtain ⟨ρ, r1, r2⟩ := N.exists_midRep (Φ.𝔊 t₀).ha g0.1 fun q hq => hn (hq ▸ N.mem q)
  have cf := f1.self_of_nhds.continuousAt
  refine ⟨fun q => ρ (q.1.2, f (q.1.1, q.2)), ?_, ?_⟩
  · have t1 : Tendsto (fun q : (P × (I → ℂ)) × S'.S => (q.1.1, q.2)) (𝓝 ((Φ.θ t₀, (Φ.𝔊 t₀).a), y₀)) (𝓝 (Φ.θ t₀, y₀)) := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).tendsto _
    have t2 : Tendsto (fun q : (P × (I → ℂ)) × S'.S => (q.1.2, f (q.1.1, q.2))) (𝓝 ((Φ.θ t₀, (Φ.𝔊 t₀).a), y₀)) (𝓝 ((Φ.𝔊 t₀).a, f (Φ.θ t₀, y₀))) :=
      ((continuous_snd.comp continuous_fst).tendsto ((Φ.θ t₀, (Φ.𝔊 t₀).a), y₀)).prodMk_nhds (cf.tendsto.comp t1)
    filter_upwards [t1.eventually f1, t2.eventually r1] with q q1 q2
    have s1 : ContMDiffAt (𝓘(ℝ, P × (I → ℂ)).prod 𝓘(ℝ, E2)) (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) ∞ (fun q : (P × (I → ℂ)) × S'.S => (q.1.1, q.2)) q :=
      (contDiff_fst.contMDiff.comp contMDiff_fst).contMDiffAt.prodMk contMDiffAt_snd
    have s2 := ContMDiffAt.comp (I' := 𝓘(ℝ, P).prod 𝓘(ℝ, E2)) (g := f) (f := fun q : (P × (I → ℂ)) × S'.S => (q.1.1, q.2)) q q1 s1
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, I → ℂ).prod 𝓘(ℝ, E2)) (g := ρ) (f := fun q : (P × (I → ℂ)) × S'.S => (q.1.2, f (q.1.1, q.2))) q q2
      ((contDiff_snd.contMDiff.comp contMDiff_fst).contMDiffAt.prodMk s2)
  · have t0 : Tendsto (fun z : T × S'.S => z.1) (𝓝 (t₀, y₀)) (𝓝 t₀) := continuousAt_fst
    have t2 : Tendsto (fun z : T × S'.S => f (Φ.θ z.1, z.2)) (𝓝 (t₀, y₀)) (𝓝 (f (Φ.θ t₀, y₀))) := cf.tendsto.comp ((cθ.tendsto.comp t0).prodMk_nhds continuousAt_snd)
    filter_upwards [f2, ((ca.tendsto.comp t0).prodMk_nhds t2).eventually r2] with z z1 z2
    obtain ⟨z5, z6⟩ := z2 (Φ.𝔊 z.1).ha
    refine ⟨z5, z1.2.1, z1.2.2.trans ?_⟩
    rcases z6 with h6 | ⟨i, hi, b, s, u, h0, hs, h7, h8⟩
    · exact congrArg _ h6.symm
    · exact (congrArg _ h7).trans (((Φ.𝔊 z.1).G.glue i hi b s u h0 hs).trans (congrArg _ h8.symm))

include h in
/-- **The rule near a point of the core.** -/
theorem isLocalRule_core {y₀ : S'.S} (hs : y₀ ∈ tsupport μ) (hy : y₀ ∈ (Φ.𝔊' t₀).dom) (hw : y₀ ∉ W'.pts) :
    IsLocalRule hJ δ h0 hmono W W' Φ.pars (fun t => (Φ.𝔊' t).mid) (fun t => (Φ.𝔪 t).Transported J₀ μ) t₀ y₀ := by
  obtain ⟨G, g1, g2⟩ := h.exists_midRep hs hy hw
  have c1 : ContinuousAt Φ.θ t₀ := (continuous_fst.comp continuous_fst).continuousAt.comp h.cont
  have c2 : ContinuousAt (fun t => (Φ.𝔊 t).a) t₀ := (continuous_snd.comp continuous_fst).continuousAt.comp h.cont
  have cV' : ContinuousAt Φ.v' t₀ := (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.comp h.cont
  have hG : ∀ᶠ q : SidePar I I' P V V' × S'.S in 𝓝 (Φ.pars t₀, y₀), ContMDiffAt (𝓘(ℝ, SidePar I I' P V V').prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : SidePar I I' P V V' × S'.S => G (q.1.1, q.2)) q := by
    have t1 : Tendsto (fun q : SidePar I I' P V V' × S'.S => (q.1.1, q.2)) (𝓝 (Φ.pars t₀, y₀)) (𝓝 ((Φ.θ t₀, (Φ.𝔊 t₀).a), y₀)) := ((continuous_fst.comp continuous_fst).prodMk continuous_snd).tendsto (Φ.pars t₀, y₀)
    filter_upwards [t1.eventually g1] with q hq
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, P × (I → ℂ)).prod 𝓘(ℝ, E2)) (g := G) (f := fun q : SidePar I I' P V V' × S'.S => (q.1.1, q.2)) q hq
      ((contDiff_fst.contMDiff.comp contMDiff_fst).contMDiffAt.prodMk contMDiffAt_snd)
  have hs := smoothTangent_change (S := S) (S' := S') (P := SidePar I I' P V V') (κ := Φ.𝔨) (κ' := Φ.𝔨') (τ := fun q => q.2.2.1) (τ' := fun q => q.2.2.2) (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)) (q₀ := Φ.pars t₀) h.smooth (h.smooth'.mono fun _ h => h.1) (h.smooth'.mono fun _ h => h.2) hG
  have g3 := g2.self_of_nhds
  have t0 : Tendsto (fun z : T × S'.S => z.1) (𝓝 (t₀, y₀)) (𝓝 t₀) := continuousAt_fst
  -- the derivative at a point
  have hd : ∀ᶠ z in 𝓝 (t₀, y₀), z.2 ∈ (Φ.𝔊' z.1).dom → ∀ v', (Φ.𝔪 z.1).Corr (G ((Φ.θ z.1, (Φ.𝔊 z.1).a), z.2)) z.2 (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G ((Φ.θ z.1, (Φ.𝔊 z.1).a), y)) z.2 v') v' := by
    have t2 : Tendsto (fun z : T × S'.S => ((Φ.θ z.1, (Φ.𝔊 z.1).a), z.2)) (𝓝 (t₀, y₀)) (𝓝 ((Φ.θ t₀, (Φ.𝔊 t₀).a), y₀)) :=
      ((c1.tendsto.comp t0).prodMk_nhds (c2.tendsto.comp t0)).prodMk_nhds continuousAt_snd
    filter_upwards [t2.eventually g1, g2.eventually_nhds] with z z1 z2 hz v'
    have z3 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y => G ((Φ.θ z.1, (Φ.𝔊 z.1).a), y)) z.2 :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, P × (I → ℂ)).prod 𝓘(ℝ, E2)) (g := G) (f := fun y : S'.S => ((Φ.θ z.1, (Φ.𝔊 z.1).a), y)) z.2 z1 (contMDiffAt_const.prodMk contMDiffAt_id)
    have z4 : Tendsto (fun y : S'.S => (z.1, y)) (𝓝 z.2) (𝓝 z) := tendsto_const_nhds.prodMk_nhds tendsto_id
    exact SideMap.Corr.of_lift (𝔪 := Φ.𝔪 z.1) (z3.mdifferentiableAt (by simp)) ((Φ.𝔊 z.1).mid_subset z2.self_of_nhds.1) hz ((z4.eventually z2).mono fun y hy => hy.2) v'
  have hT : IsTransport W (fun q : SidePar I I' P V V' × S'.S => G (q.1.1, q.2)) (fun q => (shiftJ S.j (Φ.𝔨 q.1.2.2.1) (G (q.1.1, q.2))).comp ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G (q.1.1, y)) q.2).comp (shiftInv S'.j (Φ.𝔨' q.1.2.2.2) q.2)))
      (fun q => μ q.2) (Φ.pars t₀) y₀ := by
    refine ⟨hG, fun e => hw ((g3.2.pts_iff ((Φ.𝔊 t₀).mid_subset g3.1) hy).1 e), hs, ?_, Eventually.of_forall fun q => (h.cutoff q.2).comp q contMDiffAt_snd⟩
    intro v w hvw
    have k1 := (hd.self_of_nhds hy v).vec
    have k2 := (hd.self_of_nhds hy w).vec
    rw [show mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G ((Φ.θ t₀, (Φ.𝔊 t₀).a), y)) y₀ v = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G ((Φ.θ t₀, (Φ.𝔊 t₀).a), y)) y₀ w from hvw, ← k2] at k1
    exact ((Φ.𝔊' t₀).Dπ_bijective hy).1 ((Φ.𝔪 t₀).inj _ g3.2.1 k1)
  obtain ⟨ψ, hψ⟩ := S'.exists_isHolChart y₀
  obtain ⟨U, h1, h2⟩ := hT.exists_isTransferOn (δ := δ) (h0 := h0) (hmono := hmono) (W' := W') hJ hψ hψ.1 hw
  refine isLocalRule_of hJ h1 h2 ?_
  have t1 : Tendsto (fun z : T × S'.S => Φ.v' z.1) (𝓝 (t₀, y₀)) (𝓝 (Φ.v' t₀)) := cV'.tendsto.comp t0
  have t3 : ∀ᶠ z : T × S'.S in 𝓝 (t₀, y₀), z.2 ∉ W'.pts := continuousAt_snd.eventually (EndSystem.eventually_notMem hw)
  filter_upwards [hd, g2, t1.eventually h.smooth', t3, (continuousAt_snd (p := (t₀, y₀))).eventually (ψ.open_source.mem_nhds hψ.1)] with z z1 z2 z3 z4 hz2 η η' hK hM
  refine transportForm_eq hψ hz2 (hK.anti' _) fun v => ?_
  have hz := (Φ.𝔊' z.1).mid_subset hM
  have z5 := z1 hz (shiftInv S'.j (Φ.𝔨' (Φ.v' z.1)) z.2 v)
  have z6 := hK.val _ (fun h => z4 ((z2.2.pts_iff ((Φ.𝔊 z.1).mid_subset z2.1) hz).1 h)) z2.1 _ hM _ _ z5
  have z7 : shiftJ S'.j (Φ.𝔨' (Φ.v' z.1)) z.2 (shiftInv S'.j (Φ.𝔨' (Φ.v' z.1)) z.2 v) = v := DFunLike.congr_fun (shiftJ_comp_shiftInv (z3.2 z.2)) v
  rw [Φ.hκ, Φ.hκ', z7] at z6
  exact z6

include h in
/-- **The rule at a nodal point of `S'` with parameter `0`.** -/
theorem isLocalRule_neck {β : ℝ → ℝ} (hβ : IsCutoff β) (q' : I' × Bool) (hs : N'.pt q' ∈ tsupport μ) (hq : (Φ.𝔊' t₀).a q'.1 = 0) :
    IsLocalRule hJ δ h0 hmono W W' Φ.pars (fun t => (Φ.𝔊' t).mid) (fun t => (Φ.𝔪 t).Transported J₀ μ) t₀ (N'.pt q') := by
  obtain ⟨hμ, q, A, Bf, U, ρ₀, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h.node q' hs hq
  have hp0 : ∀ {S : NodedSurface} {W : EndSystem S} {I : Type} (N : W.Necks I) (q : I × Bool), N.pt q = (N.φ q).symm 0 := fun N q => by
    have h := (N.disk q).hol
    rw [← h.2.1, (N.φ q).left_inv h.1]
  -- the radius
  obtain ⟨ρ, r1, r2, r3⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₀ ∧ ∀ z : ℂ, ‖z‖ < ρ → μ ((N'.φ q').symm z) = 1 := by
    have c : ContinuousAt (N'.φ q').symm 0 := (N'.φ q').continuousAt_symm ((N'.disk q').target (by simp))
    have hμ' : ∀ᶠ y in 𝓝 ((N'.φ q').symm 0), μ y = 1 := by rw [← hp0]; exact hμ
    obtain ⟨ρ, a1, a2⟩ := Metric.eventually_nhds_iff_ball.1 (c.eventually hμ')
    exact ⟨min ρ ρ₀, lt_min a1 h1, min_le_right _ _, fun z hz => a2 z (mem_ball_zero_iff.2 (hz.trans_le (min_le_left _ _)))⟩
  have hl : ∀ {S : NodedSurface} {W : EndSystem S} {I : Type} [Fintype I] {N : W.Necks I} (𝔊 : NeckSide N), ∀ i, 𝔊.a i ≠ 0 → 0 ≤ glLength (𝔊.a i) := fun 𝔊 => Necks.NeckGluing.len_pos 𝔊.ha
  have d1 : N.pt q ∈ (Φ.𝔊 t₀).dom := by rw [hp0]; exact (Φ.𝔊 t₀).mem_below_of_zero h7 (hl _) (by simp)
  have d2 : N'.pt q' ∈ (Φ.𝔊' t₀).dom := by rw [hp0]; exact (Φ.𝔊' t₀).mem_below_of_zero hq (hl _) (by simp)
  have hw := fun m => h8.weight_eq d1 d2 (N'.mem q') m
  have hw2 : ∀ m, W.w m (N.pt (q.1, !q.2)) = W.w m (N.pt q) := fun m => by
    obtain ⟨i, b⟩ := q
    cases b
    · exact (N.weight i m).symm
    · exact N.weight i m
  have t1 : Tendsto (fun w : SidePar I I' P V V' => w.1.1) (𝓝 (Φ.pars t₀)) (𝓝 (Φ.θ t₀)) := (continuous_fst.comp continuous_fst).continuousAt
  have t2 : Tendsto (fun z : SidePar I I' P V V' × (ℂ × ℂ) => (z.1.1.1, z.2)) (𝓝 (Φ.pars t₀, 0)) (𝓝 (Φ.θ t₀, 0)) := ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd).tendsto (Φ.pars t₀, (0 : ℂ × ℂ))
  have t3 : Tendsto (fun t => ‖gluingConst ((Φ.𝔊' t).a q'.1)‖ * Real.exp (4 * Real.pi)) (𝓝 t₀) (𝓝 0) := by
    have c : ContinuousAt (fun w : SidePar I I' P V V' => ‖gluingConst (w.2.1 q'.1)‖ * Real.exp (4 * Real.pi)) (Φ.pars t₀) :=
      ((contDiff_gluingConst.continuous.comp ((continuous_apply q'.1).comp (continuous_fst.comp continuous_snd))).norm.mul continuous_const).continuousAt
    have := c.tendsto.comp h.cont
    have e : ‖gluingConst ((Φ.pars t₀).2.1 q'.1)‖ * Real.exp (4 * Real.pi) = 0 := by rw [show (Φ.pars t₀).2.1 q'.1 = 0 from hq, gluingConst_zero, norm_zero, zero_mul]
    rw [e] at this; exact this
  refine isLocalRule_end hJ hβ (φ₁ := N.φ q) (φ₂ := N.φ (q.1, !q.2)) (ψ := N'.φ q') (N.disk q) (N.disk _) (N'.disk q') (N.mem q) (N.mem _) (N'.mem q')
    (fun m => (hw m).le) (fun m => ((hw m).trans (hw2 m).symm).le) h.cont (A := fun w => A w.1.1) (Bf := fun w => Bf w.1.1) (a := fun w => w.1.2 q.1) (a' := fun w => w.2.1 q'.1) (U := fun z => U (z.1.1.1, z.2)) ?_ ?_ ?_ (fun w => h6 _)
    ((contDiff_apply ℝ ℂ q.1).comp (contDiff_snd.comp contDiff_fst)) ((contDiff_apply ℝ ℂ q'.1).comp (contDiff_fst.comp contDiff_snd)) h7 hq (h9.mono fun t ht => ht.1) (fun t η η' h => ⟨h.anti', h.zero' _ (N'.mem q')⟩)
    (Eventually.of_forall fun t h r hr hrM => (Necks.polar_mem_below (N := N') h q'.2 hr (Necks.NeckGluing.mid_pos (Φ.𝔊' t).ha)).1 hrM) (T₂ := -Real.log ρ) ?_
  · filter_upwards [t1.eventually h3] with w hw using ContDiffAt.comp (g := A) (f := fun w : SidePar I I' P V V' => w.1.1) w hw (contDiffAt_fst.comp w contDiffAt_fst)
  · exact ContinuousAt.comp (g := Bf) (f := fun w : SidePar I I' P V V' => w.1.1) h4.self_of_nhds.continuousAt t1
  · filter_upwards [t2.eventually h5] with z hz
    exact ContDiffAt.comp (g := U) (f := fun z : SidePar I I' P V V' × (ℂ × ℂ) => (z.1.1.1, z.2)) z hz ((contDiffAt_fst.comp z (contDiffAt_fst.comp z contDiffAt_fst)).prodMk contDiffAt_snd)
  · filter_upwards [h9, t3.eventually (gt_mem_nhds (show (0 : ℝ) < ρ ^ 2 by positivity))] with t a1 a2 η η' hK
    exact hK.endRel r1 (r2.trans_lt h2) (fun z hz hz' => a1.2 z (hz.trans_le r2) fun hc => (div_le_div_of_nonneg_left (norm_nonneg _) r1 r2).trans_lt (hz' hc)) a2 r3

include h in
/-- **A local rule near every point of `S'`.** -/
theorem isLocalRule_all {β : ℝ → ℝ} (hβ : IsCutoff β) (y₀ : S'.S) : IsLocalRule hJ δ h0 hmono W W' Φ.pars (fun t => (Φ.𝔊' t).mid) (fun t => (Φ.𝔪 t).Transported J₀ μ) t₀ y₀ := by
  by_cases hs : y₀ ∈ tsupport μ
  swap
  · refine isLocalRule_of hJ (mem_univ _) (isTransferOn_zero hJ _ isOpen_univ) ?_
    filter_upwards [(continuousAt_snd (p := (t₀, y₀))).eventually ((isClosed_tsupport μ).isOpen_compl.mem_nhds hs)] with z hz η η' hK hM
    exact (hK.off _ hM (image_eq_zero_of_notMem_tsupport hz)).symm
  by_cases hd : y₀ ∈ (Φ.𝔊' t₀).dom
  swap
  · refine isLocalRule_zero hJ ?_
    have c1 : ContinuousAt (fun t => (Φ.𝔊' t).a) t₀ := (continuous_fst.comp continuous_snd).continuousAt.comp h.cont
    have t0 : Tendsto (fun z : T × S'.S => z.1) (𝓝 (t₀, y₀)) (𝓝 t₀) := continuousAt_fst
    exact ((c1.tendsto.comp t0).prodMk_nhds continuousAt_snd).eventually (N'.eventually_notMem_mid (Φ.𝔊' t₀).ha hd)
  by_cases hw : y₀ ∈ W'.pts
  · obtain ⟨q', rfl⟩ := h.supp y₀ hw hs
    refine h.isLocalRule_neck hJ hβ q' hs (by_contra fun h' => hd q'.1 h' q'.2 ⟨0, mem_closedBall_self (Real.exp_pos _).le, ?_⟩)
    have h1 := (N'.disk q').hol
    rw [← h1.2.1, (N'.φ q').left_inv h1.1]
  · exact h.isLocalRule_core hJ hs hd hw

include h in
/-- **The operators which transport the forms.** -/
theorem exists_operator {β : ℝ → ℝ} (hβ : IsCutoff β) : ∃ (O : Set (SidePar I I' P V V')) (B : SidePar I I' P V V' → (W.cform hJ 2 le_rfl) 0 →L[ℝ] (W'.cform hJ 2 le_rfl) 0),
    IsOpen O ∧ Φ.pars t₀ ∈ O ∧ ScFibMap (E := ScBanach.const (SidePar I I' P V V')) O B ∧
      ∀ᶠ t in 𝓝 t₀, ∀ v η', (Φ.𝔪 t).Transported J₀ μ (evLin hJ W 2 le_rfl 0 v) η' → ∀ y ∈ (Φ.𝔊' t).mid, evLin hJ W' 2 le_rfl 0 (B (Φ.pars t) v) y = η' y :=
  exists_ruleOp (δ := fun m => (m : ℝ)) (h0 := by simp) (hmono := Nat.strictMono_cast) hJ h.cont (h.isLocalRule_all hJ hβ)

end IsSmoothAt

end SideFam

end SFT
