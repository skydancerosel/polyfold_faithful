import GWMemoir.P1BunY13

/-!
# The fibre map along a lift, reduced to the operators

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Theorem 2.57 (p. 58), Proposition 3.39 (p. 94) and §4 (pp. 101–121), for two
ghost-bubble charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

Along a lift `GWMemoir.P1ng1Lift` the glued maps satisfy `G_{q'} = g ∘ G_q ∘ D`, with the change of
target `g = M_{c'}⁻¹ ∘ M_c` and the domain map `D = M_{p(κ)}` of the main sphere.  A form `ϖ` along
`G_q` goes to `dg ∘ D^* ϖ` along `G_{q'}`.  A vector `w` of the fibre at `q`, represented by a pair
`F` of forms, has the glued form `H_q F`, and `B_{q'} H_{q'}` is represented by `ρ_{a'}`
(`GWMemoir.p1bz11_BH_rep`).  So it is enough to find, sc-smoothly in all variables, a pair `F'` with
`H_{q'} F' = dg ∘ D^*(H_q F)`; no condition on the anti-glued part of `F'` is needed.

* `p1byFwd c c' f a η ϖ = dg ∘ D^* ϖ`, `D = M_f`; **`p1by_fwd_Pl`**: it is the push-forward of the
  forms by `μ_p`, read along the glued maps;
* `P1byPreN`, `P1byPreZ`: the condition on `w ↦ w'` over `a ≠ 0` and over `a = 0`;
* `P1byLiftPre NF rb`: near `(0, x₀)` there is a family of fibre maps, sc-smooth with its
  `[1]`-part, with these conditions;
* **`p1by_fib_P`**: the projections `P_{b(q)}` at an sc-smooth parameter are a family of fibre maps;
* **`p1by_liftFib_of_pre`**: `P1byLiftPre NF rb → P1byLiftFib NF rb` for `rb ≤ p1bzRadF NF`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The push-forward of forms along the glued maps -/

section Fwd

/-- **The derivative of the change of target** `g = M_{c'}⁻¹ ∘ M_c`. -/
def p1byDg (c c' : p1Conf3) (y : S2) : E2 →L[ℝ] E2 :=
  mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1ng1Tg c c') y

/-- **`ϖ ↦ dg ∘ D^* ϖ`**, `g = M_{c'}⁻¹ ∘ M_c` at the values of `G_a(η) ∘ D`, `D = M_f`. -/
def p1byFwd (c c' f : p1Conf3) (a : ℂ) (η : Section E2 twoSpheres) (ϖ : Form E2 sphere3) :
    Form E2 sphere3 :=
  p1bu1Mz (fun z => p1byDg c c' (p1bu1G a η (p1Mob f z)))
    (zwPull (p1MAutDiffeo (p1MobAut f)) ϖ)

/-- `dψ' ∘ dN = d(ψ' ∘ N)` and `dN ∘ d(N⁻¹) = 1`, for the change of target. -/
lemma p1by_tg_Di (c c' : p1Conf3) (a : ℂ) (η : Section E2 twoSpheres) (y : S2) :
    (p1byDg c c' (p1bu1G a η ((t4kM a).symm y))).comp (p1bz12Di η (p1MobAut c) a y) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c').ψ (p1bz12U a η (p1MobAut c) y) := by
  set w := p1bu1G a η ((t4kM a).symm y) with hw
  have h1 : p1byDg c c' w =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c').ψ ((p1MobAut c).φ w) : E2 →L[ℝ] E2).comp
        ((p1MobAut c).d w) :=
    mfderiv_comp w ((p1MobAut c').smooth_ψ.mdifferentiableAt (by simp))
      ((p1MobAut c).smooth_φ.mdifferentiableAt (by simp))
  have key : ∀ {A B C : E2 →L[ℝ] E2}, B.comp C = ContinuousLinearMap.id ℝ E2 →
      (A.comp B).comp C = A := fun {A B C} h => by
    rw [ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.comp_id]
  exact (congrArg (fun T : E2 →L[ℝ] E2 => T.comp (p1bz12Di η (p1MobAut c) a y)) h1).trans
    (key (p1bz12_D_Di η (p1MobAut c) y))

/-- The pull-back of `L ∘ ζ`. -/
lemma p1by_pull_Mz (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (L : S2 → E2 →L[ℝ] E2)
    (ζ : Form E2 sphere3) :
    zwPull N (p1bu1Mz L ζ) = p1bu1Mz (fun z => L (N z)) (zwPull N ζ) :=
  funext fun z : S2 => ContinuousLinearMap.comp_assoc (L (N z)) (ζ (N z))
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N z : E2 →L[ℝ] E2)

/-- `L ∘ (K ∘ ζ) = (L ∘ K) ∘ ζ`. -/
lemma p1by_Mz_Mz (L K : S2 → E2 →L[ℝ] E2) (ζ : Form E2 sphere3) :
    p1bu1Mz L (p1bu1Mz K ζ) = p1bu1Mz (fun z => (L z).comp (K z)) ζ :=
  funext fun z : S2 => (ContinuousLinearMap.comp_assoc (L z) (K z) (ζ z)).symm

/-- **The push-forward by `μ` read along the glued maps**: if `μ(M_a(D z)) = M_{a'} z` and
`u'(μ y) = u(y)` then `Pl_{q'}(μ_* ζ) = dg ∘ D^*(Pl_q ζ)`. -/
theorem p1by_fwd_Pl {c c' f : p1Conf3} {a a' : ℂ} {η η' : Section E2 twoSpheres}
    (μ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (hD : ∀ z, μ (t4kM a (p1Mob f z)) = t4kM a' z)
    (hu : ∀ y, p1bz12U a' η' (p1MobAut c') (μ y) = p1bz12U a η (p1MobAut c) y)
    (ζ : Form E2 sphere3) :
    p1bz12Pl η' (p1MobAut c') a' (zwPull μ.symm ζ) =
      p1byFwd c c' f a η (p1bz12Pl η (p1MobAut c) a ζ) := by
  have eD : (t4kM a').trans μ.symm = (p1MAutDiffeo (p1MobAut f)).trans (t4kM a) :=
    Diffeomorph.ext fun z => by
      change μ.symm (t4kM a' z) = t4kM a (p1Mob f z)
      rw [← hD z]; exact μ.symm_apply_apply _
  rw [p1byFwd, p1bz12Pl, p1bz12Pl, p1by_pull_Mz, p1by_pull_Mz, p1by_pull_Mz, p1by_Mz_Mz,
    ← zwPull_trans, ← zwPull_trans, eD]
  refine congrArg (fun L => p1bu1Mz L (zwPull ((p1MAutDiffeo (p1MobAut f)).trans (t4kM a)) ζ))
    (funext fun z : S2 => ?_)
  have h := p1by_tg_Di c c' a η (t4kM a (p1Mob f z))
  have e : (t4kM a).symm (t4kM a (p1Mob f z)) = p1Mob f z := (t4kM a).symm_apply_apply _
  rw [e] at h
  refine Eq.trans ?_ h.symm
  let dψ : S2 → (E2 →L[ℝ] E2) := fun r => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c').ψ r
  exact congrArg dψ ((congrArg (p1bz12U a' η' (p1MobAut c')) (hD z).symm).trans (hu _))

/-- **The push-forward of an anti-linear form by a holomorphic `μ`** is anti-linear. -/
theorem p1by_push_anti (μ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    (hμ : ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) μ y : E2 →L[ℝ] E2).comp (jStdMap y) =
      (jStdMap (μ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) μ y : E2 →L[ℝ] E2))
    {u u' : S2 → S2} (hu : ∀ y, u' (μ y) = u y) {ζ : Form E2 sphere3}
    (hz : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd (u y) y) (y : S2) :
    zwPull μ.symm ζ y ∈ sphere3.antiLinearForms jStd (u' y) y := by
  have hs := zr_holo_symm (X := sphere3) (N := μ) hμ y
  have e : u' y = u (μ.symm y) := by
    rw [← hu]; exact congrArg u' (μ.apply_symm_apply y).symm
  rw [e]
  refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
  have h1 := (NodalSurface.mem_antiLinearForms _ _).1 (hz (μ.symm y))
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) μ.symm y v)
  have h2 := congrArg (fun T : E2 →L[ℝ] E2 => ζ (μ.symm y) (T v)) hs
  exact h1.trans (congrArg (fun r : E2 => -r) h2.symm)

end Fwd

/-! ## 2. The projections at an sc-smooth parameter -/

section Proj

variable {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] {W : ScBanach}

/-- **The projections `P_{b(q)}` at an sc-smooth parameter** are sc-smooth with their
`[1]`-part. -/
theorem p1by_fib_P (Φ : P1FibFam V) {G : Set ((parDom V' W) 0)} (hG : IsOpen G)
    {b : (parDom V' W) 0 → V} (hb : IsScSmooth (F := ScBanach.const V) G b)
    (hr : ∀ q ∈ G, ‖b q‖ < Φ.r) :
    P1BvFib (X := Φ.X) (Y := Φ.X) G fun q => (Φ.P (b q) 0 : Φ.X 0 →L[ℝ] Φ.X 0) := by
  have key : ∀ {X' : ScBanach} {f : (parDom V X') 0 → X' 0},
      IsScSmooth (E := parDom V X') (F := X') (parU V X' Φ.r) f →
      IsScSmooth (E := (parDom V' W).prod X') (F := X') (G ×ˢ univ) fun p => f (b p.1, p.2) := by
    intro X' f hf
    have hd := P1BvFib.dom (V := V') (W := W) (X := X') hG
    have h1 : IsScSmooth (E := (parDom V' W).prod X') (F := ScBanach.const V) (G ×ˢ univ)
        fun p => b p.1 :=
      IsScSmooth.comp hd (relOpen_of_isOpen hG).isScDomain hb
        (((parDom V' W).prodFstOp X').isScSmooth hd) fun p hp => hp.1
    exact IsScSmooth.comp hd isScDomain_parU hf
      (h1.scPair hd (((parDom V' W).prodSndOp X').isScSmooth hd)) fun p hp => hr _ hp.1
  exact ⟨key Φ.smooth, fun p => Φ.P (b p.1) 1 p.2, key (p1f_smooth_one Φ), fun q _ ζ =>
    (Φ.P (b q)).toBase_comm 1 ζ⟩

end Proj

/-! ## 3. The reduction -/

section Red

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (NF : P1GBNFit D)

set_option hygiene false in
local notation "EUD" => p1NEuSc D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN
set_option hygiene false in
local notation "QD" => (((ScBanach.const ℂ).prod EUD) 0)
set_option hygiene false in
local notation "ηD" => p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN
set_option hygiene false in
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)
set_option hygiene false in
local notation "repN" => IsFormRep (A := NF.C.ntAtlas) (δ := NF.C.δ) (h0 := NF.C.h0)
  (hmono := NF.C.hmono)

/-- **The condition over `a ≠ 0`**: a pair `F` represented by `w` goes to a pair `F'` represented by
`w'` with `H_{q'} F' = dg ∘ D^*(H_q F)`, `D = M_f`. -/
def P1byPreN (c c' f : p1Conf3) (q q' : QD) (w w' : (ntFib NF.C) 0) : Prop :=
  ∀ (ha : q.1 ∈ t4kΛ) (ha' : q'.1 ∈ t4kΛ) (F : Form E2 twoSpheres),
    repN (F : Form E2 sphTree2.X) w.1 → ∃ F' : Form E2 twoSpheres,
      repN (F' : Form E2 sphTree2.X) w'.1 ∧
      (p1bu1TrN ha' (ηD q'.2) (p1bu1_hU _)).H F' =
        p1byFwd c c' f q.1 (ηD q.2) ((p1bu1TrN ha (ηD q.2) (p1bu1_hU _)).H F)

/-- **The condition over `a = 0`**: a form `F` represented by `w` goes to a form `F'` represented by
`w'` with `𝓛' F' = (μ_Q ⊔ id)^*(𝓛 F)`. -/
def P1byPreZ (c c' : p1Conf3) (x x' : (EUD) 0) (w w' : (ntFib NF.C) 0) : Prop :=
  ∃ (Q : S2) (hQ0 : Q ≠ pt 0) (hQ2 : Q ≠ pt 2), P1ng1Rel0 D.hA D.hDN c c' x x' Q hQ0 hQ2 ∧
    ∀ F : Form E2 sphTree2.X, repN F w.1 → ∃ F' : Form E2 sphTree2.X, repN F' w'.1 ∧
      ∀ z, (p1byLZ NF c' x' z).comp (F' z) =
        (p1nnDom 0 Q hQ0 hQ2).pullbackForm (fun y => (p1byLZ NF c x y).comp (F y)) z

/-- **The operators along the lifts**: near `(0, x₀)` a family of fibre maps, sc-smooth with its
`[1]`-part, with the conditions `P1byPreZ` over `a = 0` and `P1byPreN` over `a ≠ 0`. -/
def P1byLiftPre (rb : ℝ) : Prop :=
  ∀ (c c' : p1Conf3) (N₂ : Set (EUD 0)) (x₀ x₀' : EUD 0) (h : ℂ × ℂ → ℂ) (z₀ : ℂ) (ρ : ℝ)
    (Z : E2 → ℂ) (v : EUD 0 → E2) (V : Set QD) (F : QD → QD),
    P1ng1Lift D.hA D.hDN D.hG D.hσ isCutoff_stdCutoff c c' N₂ x₀ x₀' h z₀ ρ Z v V F →
    ‖x₀‖ < rb → ‖x₀'‖ < rb →
    ∃ (G : Set QD) (T : QD → (ntFib NF.C) 0 →L[ℝ] (ntFib NF.C) 0),
      IsOpen G ∧ ((0 : ℂ), x₀) ∈ G ∧ G ⊆ V ∧
      P1BvFib (V := ℂ) (W := EUD) (X := ntFib NF.C) (Y := ntFib NF.C) G T ∧
      ∀ q ∈ G, ∀ w, P1byFix NF q.1 w →
        (q.1 = 0 → P1byPreZ NF c c' q.2 (F q).2 w (T q w)) ∧
        (q.1 ≠ 0 → P1byPreN NF c c' (p1nf4Cf h Z (p1nexPar Z v q)) q (F q) w (T q w))

variable {NF}

/-- Continuity of an sc-smooth map on level `0`. -/
lemma p1by_continuousOn {E F : ScBanach} {U : Set (E 0)} {f : E 0 → F 0} (hf : IsScSmooth U f) :
    ContinuousOn f U := (hf 0).continuousOn_base

/-- **The relation over `a = 0`.** -/
theorem p1by_relZ_of_pre {c c' : p1Conf3} {q q' : QD} {w w' : (ntFib NF.C) 0} (ha : q.1 = 0)
    (ha' : q'.1 = 0) (hx : ‖q.2‖ < p1bzRadF NF) (H : P1byPreZ NF c c' q.2 q'.2 w w') :
    P1byRel NF c c' q w q' w' := by
  refine ⟨fun _ => ⟨ha', ?_⟩, fun h => absurd ha h⟩
  obtain ⟨Q, hQ0, hQ2, hrel, H⟩ := H
  refine ⟨Q, hQ0, hQ2, hrel, fun ζ hζ => ⟨fun z => ?_, fun Ki' h1 h2 => ?_⟩⟩
  · have e : p1nnU0 (hA := D.hA) (hD := D.hDN) c' q'.2 z =
        p1nnU0 (hA := D.hA) (hD := D.hDN) c q.2 ((p1nnDom 0 Q hQ0 hQ2).φ z) := by
      rcases z with z | z
      · exact hrel.1 z
      · exact hrel.2 z
    rw [e]
    exact (p1nnDom 0 Q hQ0 hQ2).pullbackForm_mem jStd (hζ.1 _)
  · have hyr : ‖p1gb10ι NF 0 q.2‖ < p1bzRadF NF := by rw [p1bz_norm]; exact hx
    have Hu := (p1bzRad_spec NF.C NF.hL NF.hs0 hyr).1.unit
    choose Ki hK hK' using fun z => p1bz10_tr (p1MobAut c) NF.C.L (ntCentre2.fold z)
      (ntKEta NF.C (p1gb10ι NF 0 q.2) z) (Hu z)
    obtain ⟨F', hF', e⟩ := H _ (hζ.2 Ki hK hK')
    refine p1bz10_congr (fun z _ => ?_) hF'
    have e1 : (fun y => (p1byLZ NF c q.2 y).comp ((Ki y).comp (ζ y))) = ζ := funext fun y => by
      rw [← ContinuousLinearMap.comp_assoc]
      exact (congrArg (fun T : E2 →L[ℝ] E2 => T.comp (ζ y)) (hK y)).trans
        (ContinuousLinearMap.id_comp _)
    have e2 := (e z).trans (congrArg
      (fun k : Form E2 sphTree2.X => (p1nnDom 0 Q hQ0 hQ2).pullbackForm k z) e1)
    rw [← e2, ← ContinuousLinearMap.comp_assoc, h2 z, ContinuousLinearMap.id_comp]

/-- **The relation over `a ≠ 0`.** -/
theorem p1by_relN_of_pre {c c' f : p1Conf3} {q q' : QD} {w w' : (ntFib NF.C) 0} (ha : q.1 ≠ 0)
    (ha0 : q'.1 ≠ 0) (ha2 : ‖q'.1‖ < ntSpA1 NF.C) {p : S2} (hp0 : p ≠ pt 0) (hp2 : p ≠ pt 2)
    (hk : p1nnMu p hp0 hp2 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c q.1))) =
      nodeU_chart.symm (nodeSa_kappa (nodeSa_c q'.1)))
    (hu : ∀ y, p1nnUSa (hA := D.hA) (hD := D.hDN) c' stdCutoff q'.1 q'.2 (p1nnMu p hp0 hp2 y) =
      p1nnUSa (hA := D.hA) (hD := D.hDN) c stdCutoff q.1 q.2 y)
    (hD : q.1 ∈ t4kΛ → ∀ z, p1nnMu p hp0 hp2 (t4kM q.1 (p1Mob f z)) = t4kM q'.1 z)
    (H : P1byPreN NF c c' f q q' w w') :
    P1byRel NF c c' q w q' (p1b3Rho NF.C (fun _ => q'.1) 0 w') := by
  refine ⟨fun h => absurd h ha, fun _ => ⟨ha0, p, hp0, hp2, hk, hu, fun ζ hζ => ?_⟩⟩
  obtain ⟨hΛ, hanti, hrep⟩ := hζ
  have hΛ' : q'.1 ∈ t4kΛ := ⟨ha0, ntSpA1_half NF.C ha2⟩
  have hU : ∀ (c : p1Conf3) (q : QD), q.1 ∈ t4kΛ → ∀ y,
      p1bz12U q.1 (ηD q.2) (p1MobAut c) y =
        p1nnUSa (hA := D.hA) (hD := D.hDN) c stdCutoff q.1 q.2 y := fun c q hq y => by
    change p1Mob c (p1NGl stdCutoff q.1 (p1NPre p1NLoc (ηD q.2)) ((t4kM q.1).symm y)) = _
    rw [t4kM_symm_eq hq]
    rfl
  have hu' : ∀ y, p1bz12U q'.1 (ηD q'.2) (p1MobAut c') (p1nnMuD p hp0 hp2 y) =
      p1bz12U q.1 (ηD q.2) (p1MobAut c) y := fun y => by
    rw [hU c' q' hΛ', hU c q hΛ]; exact hu y
  refine ⟨hΛ', fun y => ?_, ?_⟩
  · exact p1by_push_anti (p1nnMuD p hp0 hp2) p1nnMuD_holo hu' hanti y
  · obtain ⟨F', hF', e⟩ := H hΛ hΛ' _ hrep
    rw [P1Bu1Tr.HB _ hΛ] at e
    have e2 := p1by_fwd_Pl (p1nnMuD p hp0 hp2) (hD hΛ) hu' ζ
    rw [e2, ← e]
    exact p1bz11_BH_rep hΛ' (ηD q'.2) (p1bu1_hU _) NF.C NF.hs0 ha2 hF'

/-- **The data of a lift over `a ≠ 0`**: the relations with the point `p = P(κ)`, and
`μ_p(M_a(D z)) = M_{a'} z`. -/
theorem p1by_lift_ne {c c' : p1Conf3} {N₂ : Set (EUD 0)} {x₀ x₀' : EUD 0} {h : ℂ × ℂ → ℂ} {z₀ : ℂ}
    {ρ : ℝ} {Z : E2 → ℂ} {v : EUD 0 → E2} {V : Set QD} {F : QD → QD}
    (L : P1ng1Lift D.hA D.hDN D.hG D.hσ isCutoff_stdCutoff c c' N₂ x₀ x₀' h z₀ ρ Z v V F)
    {q : QD} (hq : q ∈ V) (ha : q.1 ≠ 0) :
    ∃ (p : S2) (hp0 : p ≠ pt 0) (hp2 : p ≠ pt 2),
      p1nnMu p hp0 hp2 (nodeU_chart.symm (nodeSa_kappa (nodeSa_c q.1))) =
        nodeU_chart.symm (nodeSa_kappa (nodeSa_c (F q).1)) ∧
      (∀ y, p1nnUSa (hA := D.hA) (hD := D.hDN) c' stdCutoff (F q).1 (F q).2
          (p1nnMu p hp0 hp2 y) = p1nnUSa (hA := D.hA) (hD := D.hDN) c stdCutoff q.1 q.2 y) ∧
      (q.1 ∈ t4kΛ → ∀ z, p1nnMu p hp0 hp2 (t4kM q.1 (p1Mob (p1nf4Cf h Z (p1nexPar Z v q)) z)) =
        t4kM (F q).1 z) := by
  have ha' : (F q).1 ≠ 0 := fun e => ha ((L.zero_iff q hq).2 e)
  have hF1 := L.fst q hq
  have hκ := L.memD q hq
  have ha'' : (p1nexPar Z v q).1 ≠ 0 := by rw [← hF1]; exact ha'
  obtain ⟨hP0, hP2, -⟩ := p1nf4_P_ne (κ := p1nexPar Z v q) hκ.2.2.2.2.1 hκ.2.2.2.2.2
  have hpar : sdnl_cZ q.1 = h (sdnl_cZ (p1nexPar Z v q).1, Z (p1nexPar Z v q).2) := by
    rw [L.par_eq q hq, hF1]; rfl
  have hlt := (L.fst_lt q hq).trans_le (saA1_le_half D.hG)
  have h4 : ‖sdnl_cZ (p1nexPar Z v q).1‖ < 1 / 4 := by
    rw [sdnl_cZ_eq ha'', ← hF1]
    exact nodeSa_norm_c_lt ha' hlt
  refine ⟨p1nf4P h Z (p1nexPar Z v q), hP0, hP2, ?_, fun y => ?_, fun hΛ z => ?_⟩
  · have h1 := p1ng1_mu_kappa L.inv hκ ha'' h4 hP0 hP2
    rw [← hpar, sdnl_cZ_eq ha, sdnl_cZ_eq ha'', ← hF1] at h1
    exact h1
  · have h1 := p1ng1_USa_of_rel hκ ha'' ha hpar (x := q.2) (x' := (F q).2) (c := c) (c' := c')
      (β := stdCutoff) (fun y => by rw [← hF1]; exact L.rel_ne q hq ha y) hP0 hP2 y
    rw [← hF1] at h1
    exact h1
  · have h1 := p1nf4_mu_mob_dom hκ.2.1 hκ.2.2.1 hP0 hP2 z
    rw [← hpar, sdnl_cZ_eq ha, sdnl_cZ_eq ha'', ← hF1] at h1
    rw [t4kM_eq hΛ, t4kM_eq ⟨ha', hlt⟩, ← h1, p1nf4Cf, ← hpar, sdnl_cZ_eq ha, sdnl_cZ_eq ha'',
      ← hF1]

/-- **The fibre statement for the lifts from the operators.** -/
theorem p1by_liftFib_of_pre {rb : ℝ} (hrb : rb ≤ p1bzRadF NF) (H : P1byLiftPre NF rb) :
    P1byLiftFib NF rb := by
  intro c c' N₂ x₀ x₀' h z₀ ρ Z v V F L hx hx'
  obtain ⟨G₀, T, hG₀, hm₀, hs₀, hT, HT⟩ := H c c' N₂ x₀ x₀' h z₀ ρ Z v V F L hx hx'
  have hFc := p1by_continuousOn L.smooth
  -- the shrunk neighbourhood
  set r := min (ntA0 NF.C) (ntSpA1 NF.C) with hr
  have hr0 : 0 < r := lt_min (ntA0_pos NF.C) (ntSpA1_pos NF.C)
  set S : Set QD := {q | ‖q.1‖ < r} with hS
  have hSo : IsOpen S := isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  set G : Set QD := (G₀ ∩ (V ∩ F ⁻¹' S)) ∩ {q | ‖q.2‖ < rb} with hG
  have hGo : IsOpen G := (hG₀.inter (hFc.isOpen_inter_preimage L.isOpen hSo)).inter
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hGd : IsScDomain ((ScBanach.const ℂ).prod EUD) G := (relOpen_of_isOpen hGo).isScDomain
  have hGV : G ⊆ V := fun q hq => hq.1.2.1
  have hFG : IsScSmooth G F := IsScSmooth.of_subset hGd hGV L.smooth
  have hF1 : IsScSmooth (F := ScBanach.const ℂ) G fun q => (F q).1 := hFG.fst hGd
  have hlt : ∀ q ∈ G, ‖(F q).1‖ < r := fun q hq => hq.1.2.2
  have hP := p1by_fib_P (W := EUD) (ΦN) hGo hF1 fun q hq =>
    (hlt q hq).trans_le (min_le_left _ _)
  have hTG := hT.mono hGo fun q hq => hq.1.1
  refine ⟨G, fun q => ((ΦN).P (F q).1 0 : (ntFib NF.C) 0 →L[ℝ] (ntFib NF.C) 0).comp (T q),
    ⟨⟨hm₀, L.mem, ?_⟩, hx⟩, hGV, ⟨hGo, hFG, P1BvFib.comp hGo hP hTG, fun q hq w hw => ⟨?_, ?_⟩⟩⟩
  · change ‖(F ((0 : ℂ), x₀)).1‖ < r
    rw [L.base]
    change ‖(0 : ℂ)‖ < r
    rw [norm_zero]; exact hr0
  · exact (ΦN).idem _ ((hlt q hq).trans_le (min_le_left _ _)) _
  · by_cases ha : q.1 = 0
    · have ha' := (L.zero_iff q (hGV hq)).1 ha
      have e : ((ΦN).P (F q).1 0 : (ntFib NF.C) 0 →L[ℝ] (ntFib NF.C) 0) (T q w) = T q w := by
        rw [ha']; exact (ΦN).zero _
      change P1byRel NF c c' q w (F q) (((ΦN).P (F q).1 0 : (ntFib NF.C) 0 →L[ℝ] _) (T q w))
      rw [e]
      exact p1by_relZ_of_pre ha ha' (hq.2.trans_le hrb) ((HT q hq.1.1 w hw).1 ha)
    · obtain ⟨p, hp0, hp2, hk, hu, hD⟩ := p1by_lift_ne L (hGV hq) ha
      exact p1by_relN_of_pre ha (fun e => ha ((L.zero_iff q (hGV hq)).2 e))
        ((hlt q hq).trans_le (min_le_right _ _)) hp0 hp2 hk hu hD ((HT q hq.1.1 w hw).2 ha)

end Red

end GWMemoir
