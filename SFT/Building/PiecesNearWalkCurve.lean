import SFT.Building.PiecesNearWalkConst
import SFT.Building.ConvergesHolomorphic

/-!
# Holomorphic maps on strips, and local regularity of holomorphic buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, arXiv 1808.07147, Lectures 3, 7, 8; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.

* `HolStrip k κ p`: a map `κ : ℝ² → S` into a surface is smooth near `p`, and holomorphic at `p` for the structure `k`.
* `CurveHol J a u p`: `(a, u) : ℝ² → ℝ × Q` is smooth near `p` and `J̃`-holomorphic at `p`; `TgtHol`: the same, read in `ℝ × ℝᴺ`, up to equality near `p`.  These conditions do not change under shifts
  of the target, translations and the reflections `p ↦ c - p`.
* **`BuildingData.IsBuilding.cylHol_on`**: a building whose map is holomorphic on an open set is smooth there, off the punctures and nodal points.
* `IsCylStep.holStrip`: the coordinate of an orbit cylinder of a chain is holomorphic, if the map of the building is.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

/-! ## 1. Maps on strips -/

section Strip

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M] [TopologicalSpace M'] [ChartedSpace E2 M'] [IsManifold 𝓘(ℝ, E2) ∞ M']
  {k : AlmostComplexStructure E2 M} {k' : AlmostComplexStructure E2 M'}

/-- `κ : ℝ² → S` is smooth near `p`, and holomorphic at `p`: `∂_t κ = k ∂_s κ`. -/
def HolStrip (k : AlmostComplexStructure E2 M) (κ : ℝ × ℝ → M) (p : ℝ × ℝ) : Prop :=
  ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ κ p ∧
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) κ p : ℝ × ℝ →L[ℝ] E2) (0, 1) = k.J (κ p) ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) κ p : ℝ × ℝ →L[ℝ] E2) (1, 0))

/-- Another structure which is equal at the point. -/
lemma HolStrip.change {k₁ : AlmostComplexStructure E2 M} {κ : ℝ × ℝ → M} {p : ℝ × ℝ} (h : HolStrip k κ p) (e : k₁.J (κ p) = k.J (κ p)) : HolStrip k₁ κ p := ⟨h.1, by rw [e]; exact h.2⟩

/-- Composition with a holomorphic map of surfaces. -/
lemma HolStrip.comp {κ : ℝ × ℝ → M} {p : ℝ × ℝ} (h : HolStrip k κ p) {f : M → M'} (hf : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ f (κ p))
    (hh : ∀ v : E2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f (κ p) : E2 →L[ℝ] E2) (k.J (κ p) v) = k'.J (f (κ p)) ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f (κ p) : E2 →L[ℝ] E2) v)) : HolStrip k' (fun q => f (κ q)) p := by
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (fun q => f (κ q)) p = _ := mfderiv_comp p (hf.mdifferentiableAt (by simp)) (h.1.mdifferentiableAt (by simp))
  have e : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (fun q => f (κ q)) p : ℝ × ℝ →L[ℝ] E2) v = (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) f (κ p) : E2 →L[ℝ] E2) ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) κ p : ℝ × ℝ →L[ℝ] E2) v) := fun v => by
    rw [h1]; rfl
  exact ⟨hf.comp p h.1, (e _).trans (((congrArg _ h.2).trans (hh _)).trans (congrArg _ (e _)).symm)⟩

/-- `(a, u) : ℝ² → ℝ × Q` is smooth near `p`, and `J̃`-holomorphic at `p`. -/
def CurveHol (J : H.CompatibleJ) (a : ℝ × ℝ → ℝ) (u : ℝ × ℝ → Q) (p : ℝ × ℝ) : Prop :=
  ContDiffAt ℝ ∞ a p ∧ ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ u p ∧ cylT E a u p (1, 0) + J.Jtilde (u p) (cylT E a u p (0, 1)) = 0

/-- **A holomorphic map on a surface along a holomorphic strip.** -/
lemma CylHol.strip {a : M → ℝ} {u : M → Q} {κ : ℝ × ℝ → M} {p : ℝ × ℝ} (h : CylHol J.Jtilde k a u (κ p)) (hκ : HolStrip k κ p) : CurveHol J (fun q => a (κ q)) (fun q => u (κ q)) p := by
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q => a (κ q)) p = _ := mfderiv_comp p (h.smooth_a.mdifferentiableAt (by simp)) (hκ.1.mdifferentiableAt (by simp))
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun q => u (κ q)) p = _ := mfderiv_comp p (h.smooth_u.mdifferentiableAt (by simp)) (hκ.1.mdifferentiableAt (by simp))
  have e : ∀ v : ℝ × ℝ, cylT E (fun q => a (κ q)) (fun q => u (κ q)) p v = tmapM (E := E) a u (κ p) ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) κ p : ℝ × ℝ →L[ℝ] E2) v) := fun v => by
    unfold cylT
    rw [← mfderiv_eq_fderiv, h1, h2]; rfl
  refine ⟨contMDiffAt_iff_contDiffAt.1 (h.smooth_a.comp p hκ.1), h.smooth_u.comp p hκ.1, ?_⟩
  have e1 : cylT E (fun q => a (κ q)) (fun q => u (κ q)) p (0, 1) = J.Jtilde (u (κ p)) (cylT E (fun q => a (κ q)) (fun q => u (κ q)) p (1, 0)) :=
    (e _).trans (((congrArg _ hκ.2).trans (h.holo _)).trans (congrArg _ (e _)).symm)
  rw [e1, show J.Jtilde (u (κ p)) (J.Jtilde (u (κ p)) _) = _ from J.toCylJ.sq (u (κ p)) _, add_neg_cancel]

lemma CurveHol.congr {a a' : ℝ × ℝ → ℝ} {u u' : ℝ × ℝ → Q} {p : ℝ × ℝ} (h : CurveHol J a u p) (ha : a' =ᶠ[𝓝 p] a) (hu : u' =ᶠ[𝓝 p] u) : CurveHol J a' u' p := by
  refine ⟨h.1.congr_of_eventuallyEq ha, h.2.1.congr_of_eventuallyEq hu, ?_⟩
  have e : ∀ v, cylT E a' u' p v = cylT E a u p v := fun v => by unfold cylT; rw [ha.fderiv_eq, hu.mfderiv_eq]; rfl
  rw [e, e, hu.self_of_nhds]; exact h.2.2

/-- The differential after an affine change of the variables with the linear part `±1`. -/
lemma CurveHol.affine {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} {p : ℝ × ℝ} {ε : ℝ} {c : ℝ × ℝ} (h : CurveHol J a u (ε • p + c)) (c₀ : ℝ) : CurveHol J (fun q => a (ε • q + c) + c₀) (fun q => u (ε • q + c)) p := by
  have hg : HasFDerivAt (fun q : ℝ × ℝ => ε • q + c) (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := ((hasFDerivAt_id p).const_smul ε).add_const c
  have hgs : ContDiff ℝ ∞ fun q : ℝ × ℝ => ε • q + c := (contDiff_id.const_smul ε).add contDiff_const
  have h1 : HasFDerivAt (fun q => a (ε • q + c) + c₀) ((fderiv ℝ a (ε • p + c)).comp (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ))) p :=
    ((h.1.differentiableAt (by simp)).hasFDerivAt.comp p hg).add_const c₀
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun q => u (ε • q + c)) p = _ := (((h.2.1.mdifferentiableAt (by simp)).hasMFDerivAt).comp p hg.hasMFDerivAt).mfderiv
  have e : ∀ v, cylT E (fun q => a (ε • q + c) + c₀) (fun q => u (ε • q + c)) p v = ε • cylT E a u (ε • p + c) v := fun v => by
    unfold cylT
    rw [h1.fderiv, h2]
    refine Prod.ext ?_ ?_
    · change fderiv ℝ a (ε • p + c) (ε • v) = ε • fderiv ℝ a (ε • p + c) v
      exact map_smul _ _ _
    · change (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u (ε • p + c) : ℝ × ℝ →L[ℝ] E) (ε • v) = ε • (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u (ε • p + c) : ℝ × ℝ →L[ℝ] E) v
      exact map_smul _ _ _
  refine ⟨(h.1.comp p hgs.contDiffAt).add contDiffAt_const, h.2.1.comp p hgs.contMDiff.contMDiffAt, ?_⟩
  rw [e, e, map_smul, ← smul_add, h.2.2, smul_zero]

/-- **`f : ℝ² → ℝ × ℝᴺ` is, near `p`, a smooth map to `ℝ × Q`, and `J̃`-holomorphic at `p`.** -/
def TgtHol (J : H.CompatibleJ) {N : ℕ} (Φ : Q → RN N) (f : ℝ × ℝ → Tgt N) (p : ℝ × ℝ) : Prop := ∃ a u, (∀ᶠ q in 𝓝 p, f q = (a q, Φ (u q))) ∧ CurveHol J a u p

variable {N : ℕ} {Φ : Q → RN N} {f f' : ℝ × ℝ → Tgt N} {p : ℝ × ℝ}

lemma TgtHol.congr (h : TgtHol J Φ f p) (e : f' =ᶠ[𝓝 p] f) : TgtHol J Φ f' p := by
  obtain ⟨a, u, h1, h2⟩ := h
  exact ⟨a, u, by filter_upwards [e, h1] with q h3 h4 using h3.trans h4, h2⟩

lemma TgtHol.affine {ε : ℝ} {c : ℝ × ℝ} (h : TgtHol J Φ f (ε • p + c)) (c₀ : ℝ) : TgtHol J Φ (fun q => tShift c₀ (f (ε • q + c))) p := by
  obtain ⟨a, u, h1, h2⟩ := h
  refine ⟨_, _, ?_, h2.affine c₀⟩
  have hc : ContinuousAt (fun q : ℝ × ℝ => ε • q + c) p := by fun_prop
  filter_upwards [hc.eventually h1] with q hq
  rw [hq]; rfl

/-- A shift of the target. -/
lemma TgtHol.shift (h : TgtHol J Φ f p) (c₀ : ℝ) : TgtHol J Φ (fun q => tShift c₀ (f q)) p := by
  have h1 : TgtHol J Φ f ((1 : ℝ) • p + 0) := by rwa [one_smul, add_zero]
  simpa only [one_smul, add_zero] using h1.affine c₀

/-- Translations. -/
lemma TgtHol.translate {c : ℝ × ℝ} (h : TgtHol J Φ f (p - c)) : TgtHol J Φ (fun q => f (q - c)) p := by
  have h1 : TgtHol J Φ f ((1 : ℝ) • p + -c) := by rwa [one_smul, ← sub_eq_add_neg]
  have h2 := h1.affine 0
  refine h2.congr (.of_forall fun q => ?_)
  simp only [one_smul, ← sub_eq_add_neg]
  exact Prod.ext (add_zero _).symm rfl

/-- Reflections. -/
lemma TgtHol.reflect {c : ℝ × ℝ} (h : TgtHol J Φ f (c - p)) : TgtHol J Φ (fun q => f (c - q)) p := by
  have h1 : TgtHol J Φ f ((-1 : ℝ) • p + c) := by rwa [neg_one_smul, neg_add_eq_sub]
  have h2 := h1.affine 0
  refine h2.congr (.of_forall fun q => ?_)
  simp only [neg_one_smul, neg_add_eq_sub]
  exact Prod.ext (add_zero _).symm rfl

/-- Back to `ℝ × Q`. -/
lemma TgtHol.curveHol (hΦ : Injective Φ) {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} (h : TgtHol J Φ (fun q => (a q, Φ (u q))) p) : CurveHol J a u p := by
  obtain ⟨a', u', h1, h2⟩ := h
  exact h2.congr (h1.mono fun q hq => congrArg Prod.fst hq) (h1.mono fun q hq => hΦ (congrArg Prod.snd hq))

/-- **From points to a cylinder.** -/
lemma isJCyl_of_curveHol {S : Set ℝ} {a : ℝ × ℝ → ℝ} {u : ℝ × ℝ → Q} (h : ∀ p : ℝ × ℝ, p.1 ∈ S → CurveHol J a u p) (ha : ∀ s t, a (s, t + 1) = a (s, t)) (hu : ∀ s t, u (s, t + 1) = u (s, t)) : IsJCyl J S a u :=
  ⟨fun p hp => (h p hp.1).1.contDiffWithinAt, fun p hp => (h p hp.1).2.1.contMDiffWithinAt, ha, hu, fun p hp => (h p hp.1).2.2⟩

end Strip

/-- Polar coordinates in a holomorphic chart are holomorphic. -/
lemma holStrip_polar {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) {p : ℝ × ℝ} (hp : expPolar p ∈ φ.target) : HolStrip X.j (X.polar φ) p := by
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) ∞ (X.polar φ) p := (hφ.smooth_symm _ hp).comp p GWMemoir.contDiff_expPolar.contMDiff.contMDiffAt
  have h1 := hφ.hasMFDerivAt_symm (φ.map_target hp)
  rw [φ.right_inv hp] at h1
  have key : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar φ) p = (X.vec φ (X.polar φ p)).comp (expPolar p • areaPLin) := (h1.comp p (areaP_hasFDerivAt_expPolar p).hasMFDerivAt).mfderiv
  have e : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (X.polar φ) p : ℝ × ℝ →L[ℝ] E2) v = X.vec φ (X.polar φ p) (expPolar p * areaPLin v) := fun v => by rw [key]; rfl
  refine ⟨hs, (e _).trans (Eq.trans ?_ (congrArg _ (e _)).symm)⟩
  refine Eq.trans (congrArg _ ?_) (hφ.J_vec (φ.map_target hp) _).symm
  rw [areaPLin_apply, areaPLin_apply]
  push_cast; ring

/-! ## 2. Local regularity -/

/-- **A building whose map is holomorphic on an open set `U`** is smooth on `U`, off the punctures and the nodal points. -/
theorem BuildingData.IsBuilding.cylHol_on {X : NodedSurface} {B : BuildingData H X} {δ : OrbitsStar H → ℝ} (hB : B.IsBuilding 3 δ) (J : H.CompatibleJ) {U : Set X.S} (hU : IsOpen U)
    (hh : ∀ x ∈ U, x ∉ B.punct → x ∉ X.nodalPts → ∀ v, X.tmap B.a B.u x (X.j.J x v) = J.Jtilde (B.u x) (X.tmap B.a B.u x v)) {y : X.S} (hyU : y ∈ U) (hy : y ∉ B.punct) (hy' : y ∉ X.nodalPts) :
    CylHol J.Jtilde X.j B.a B.u y := by
  set Z := (B.punct ∪ X.nodalPts) ∪ Uᶜ with hZ
  have hZo : IsOpen Zᶜ := ((hB.finite_punct.union X.finite_nodalPts).isClosed.union hU.isClosed_compl).isOpen_compl
  have hZ' : ∀ z ∈ Zᶜ, z ∉ B.punct ∧ z ∉ X.nodalPts ∧ z ∈ U := fun z hz => ⟨fun h => hz (.inl (.inl h)), fun h => hz (.inl (.inr h)), by_contra fun h => hz (.inr h)⟩
  have hop : IsOpen B.punctᶜ := hB.finite_punct.isClosed.isOpen_compl
  have hc : ∀ z ∈ Zᶜ, ContinuousAt B.a z ∧ ContinuousAt B.u z := fun z hz =>
    ⟨hB.continuousOn_a.continuousAt (hop.mem_nhds (hZ' z hz).1), hB.continuousOn_u.continuousAt (hop.mem_nhds (hZ' z hz).1)⟩
  have h0 : ∀ z ∈ Zᶜ, crForm Z J.Jtilde B.a B.u z = 0 := fun z hz => ContinuousLinearMap.ext fun v => by
    rw [crForm_of_notMem hz, hh z (hZ' z hz).2.2 (hZ' z hz).1 (hZ' z hz).2.1, show J.Jtilde (B.u z) (J.Jtilde (B.u z) _) = _ from J.toCylJ.sq (B.u z) _, add_neg_cancel, smul_zero]; rfl
  have key : ∀ k, ∀ z ∈ Zᶜ, X.IsHlocNear (F := ℝ) (3 + k) B.a z ∧ X.IsHlocNear (F := E) (3 + k) B.u z := by
    intro k
    induction k with
    | zero => exact fun z hz => hB.regular z (hZ' z hz).1 (hZ' z hz).2.1
    | succ k ih =>
      intro z hz
      obtain ⟨φ, x, h1, -, -, h2, h3⟩ := NodedSurface.exists_shifted_chart z (hZo.mem_nhds hz)
      have h4 : ∀ᶠ w in 𝓝 z, w ∈ Zᶜ := hZo.mem_nhds hz
      refine isHlocNear_succ (Z := Z) (Nat.le_add_right 3 k) J.toCylJ.smooth J.toCylJ.sq h1 h2 (by rw [h3]; exact_mod_cast (Real.exp_pos _).ne') h4 (h4.mono hc) (h4.mono ih) ?_
      filter_upwards [h4] with w hw c f _
      refine hloc_congr (hloc_const (0 : ℝ)) ?_
      filter_upwards [hZo.mem_nhds hw] with w' hw'
      exact (congrArg (fun T : E2 →L[ℝ] ℝ × E => dTest c f (B.u w') (T (X.ds φ w'))) (h0 w' hw')).trans (map_zero _) |>.symm
  have hyZ : y ∈ Zᶜ := fun h => h.elim (fun h => h.elim hy hy') fun h => h hyU
  have h5 : ∀ᶠ z in 𝓝 y, z ∈ Zᶜ := hZo.mem_nhds hyZ
  exact ⟨contMDiffAt_of_hloc (h5.mono fun z hz => (hc z hz).1) fun k => ⟨3 + k, by omega, (key k y hyZ).1⟩,
    contMDiffAt_of_hloc (h5.mono fun z hz => (hc z hz).2) fun k => ⟨3 + k, by omega, (key k y hyZ).2⟩, hh y hyU hy hy'⟩

/-! ## 3. The orbit cylinders of a chain -/

section Step

variable {δ : WeightSequence J} {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ}
  {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0} {P : orbits H} {γ : EmbeddedLoop E Q}

/-- **The coordinate `K` of an orbit cylinder of a chain is holomorphic**, if the map of the building is holomorphic on it: this map is an immersion there. -/
theorem IsCylStep.holStrip {𝔅 : BuildingDisks B} (hv : IsCenter 𝔅 L v₀) (hγ : γ ∈ P.1.reps) {d : Bool} {σ : Step B} (h : IsCylStep 𝔅 L v₀ d P γ σ) {p : ℝ × ℝ}
    (hol : CylHol J.Jtilde (NodedSurface.sigma Y).j B.a B.u (σ.K p)) : HolStrip (NodedSurface.sigma Y).j σ.K p := by
  set S := tmapM (E := E) B.a B.u (σ.K p) with hS
  set D : ℝ × ℝ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) σ.K p with hD
  have hK := h.discs.smooth.contMDiffAt (x := p)
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun q => B.a (σ.K q)) p = _ := mfderiv_comp p (hol.smooth_a.mdifferentiableAt (by simp)) (hK.mdifferentiableAt (by simp))
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) (fun q => B.u (σ.K q)) p = _ := mfderiv_comp p (hol.smooth_u.mdifferentiableAt (by simp)) (hK.mdifferentiableAt (by simp))
  have e : ∀ v : ℝ × ℝ, cylT E (fun q => B.a (σ.K q)) (fun q => B.u (σ.K q)) p v = S (D v) := fun v => by
    unfold cylT
    rw [← mfderiv_eq_fderiv, h1, h2]; rfl
  have heq := (h.isJCyl hv hγ univ).eq p ⟨mem_univ _, mem_univ _⟩
  rw [e, e] at heq
  -- the first component
  obtain ⟨c, m, hm⟩ := h.map
  have ha : (fun q => B.a (σ.K q)) = fun q => sgn d * P.1.T * q.1 + c := funext fun q => congrArg Prod.fst ((hv.1 _ (h.notMem_punct q)).symm.trans (hm q))
  have hfa : ∀ v : ℝ × ℝ, (S (D v)).1 = sgn d * P.1.T * v.1 := fun v => by
    rw [← e]
    change fderiv ℝ (fun q => B.a (σ.K q)) p v = _
    rw [ha, ((hasFDerivAt_fst.const_mul (sgn d * P.1.T)).add_const c).fderiv]
    simp
  have hT : sgn d * P.1.T ≠ 0 := mul_ne_zero (by cases d <;> simp [sgn]) P.1.T_pos.ne'
  have hSD : ∀ v : ℝ × ℝ, S (D v) = 0 → v = 0 := fun v hv0 => by
    have k1 : v.1 = 0 := (mul_eq_zero.1 ((hfa v).symm.trans (congrArg Prod.fst hv0))).resolve_left hT
    have k2 : v = v.2 • ((0, 1) : ℝ × ℝ) := Prod.ext (by simpa using k1) (by simp)
    by_contra hne
    have k3 : v.2 ≠ 0 := fun k3 => hne (Prod.ext k1 k3)
    rw [k2, map_smul, map_smul, smul_eq_zero] at hv0
    have k4 := hv0.resolve_left k3
    rw [k4, map_zero, add_zero] at heq
    have k5 := hfa (1, 0)
    rw [heq] at k5
    exact hT (by simpa using k5.symm)
  have hDi : Injective D := (injective_iff_map_eq_zero D).2 fun v hv0 => hSD v (by rw [hv0, map_zero])
  have hDs : Surjective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (D : ℝ × ℝ →ₗ[ℝ] E2)) (by simp)).1 hDi
  have hSi : ∀ x : E2, S x = 0 → x = 0 := fun x hx => by
    obtain ⟨v, rfl⟩ := hDs x
    rw [hSD v hx, map_zero]
  have k6 : D (1, 0) + (NodedSurface.sigma Y).j.J (σ.K p) (D (0, 1)) = 0 := hSi _ (by rw [map_add, hS, hol.holo]; exact heq)
  refine ⟨hK, ?_⟩
  change D (0, 1) = (NodedSurface.sigma Y).j.J (σ.K p) (D (1, 0))
  rw [eq_neg_of_add_eq_zero_left k6, map_neg]
  exact (neg_eq_iff_eq_neg.2 (congrArg (fun T : E2 →L[ℝ] E2 => T (D (0, 1))) ((NodedSurface.sigma Y).j.sq (σ.K p)))).symm

end Step

end SFT
