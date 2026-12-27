import SFT.Building.StraightenLarge
import SFT.Building.StraightenPieceVal
import SFT.Perturbation.LevelSmoothMaps

/-!
# The straightening at the ends at which a building is cut

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 10 and 11.2, and Definition 16.4; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6.

* `exists_familyDiscChart`: the coordinate `h_x = Γ(w₀, z)` for a fixed parameter is a holomorphic chart.
* `splitVal_center`: at the centre the map `u_z` is the map of the building.
* `cutVal`: the map `u_z` in the coordinate `h_x`, with values in `ℝ × Q`; `cutVal_center`, `scAt_cutVal`.
* **`exists_cutEnd`**: for large `L` the straightened end is sc-smooth in `(τ, p)`, in the fixed coordinate of the disc, with sc-smooth constants and remainder.
* **`EndRep.eventually_strDom`**: at an end of the class `H^{k,δ}` a map is in the domain of the straightening for all large `L`, and the values which are joined lie in the tube.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

/-! ## 1. One end of a building -/

section OneEnd

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] {C : StdChoice E Q} {P : PeriodicOrbit E Q}

/-- **The coordinate `Γ(w₀, z)` is a holomorphic chart**: if `φ` is a holomorphic chart at `x`, then so is `Γ(w₀, φ)` near `x`. -/
theorem exists_familyDiscChart {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {OW : Set W} {Γ Γ' : DiscFamily W OW} {w : W} (hw : w ∈ OW)
    (h1 : ∀ z, Γ.G (w, Γ'.G (w, z)) = z) (h2 : ∀ z, Γ'.G (w, Γ.G (w, z)) = z) :
    ∃ ψ : OpenPartialHomeomorph X.S ℂ, X.IsHolChart ψ x ∧ (∀ z, ψ.symm z = φ.symm (Γ'.G (w, z))) ∧ ∀ y, ψ y = Γ.G (w, φ y) := by
  have cont : ∀ Γ : DiscFamily W OW, Continuous fun z => Γ.G (w, z) := fun Γ => continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (g := Γ.G) (f := fun z : ℂ => (w, z)) (Γ.smooth w hw z).continuousAt (Continuous.prodMk_right w).continuousAt
  let e : ℂ ≃ₜ ℂ := { toFun := fun z => Γ.G (w, z), invFun := fun z => Γ'.G (w, z), left_inv := h2, right_inv := h1, continuous_toFun := cont Γ, continuous_invFun := cont Γ' }
  have hh : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ (fun z => Γ.G (w, z)) z := ((Continuous.prodMk_right w).tendsto (0 : ℂ)).eventually (Γ.holo w hw)
  obtain ⟨U, hU, hUo, h0⟩ := _root_.mem_nhds_iff.1 hh
  have hV : IsOpen (φ.source ∩ φ ⁻¹' U) := φ.isOpen_inter_preimage hUo
  let ψ := (φ.trans e.toOpenPartialHomeomorph).restrOpen _ hV
  have hs : ψ.source = (φ.trans e.toOpenPartialHomeomorph).source ∩ (φ.source ∩ φ ⁻¹' U) := OpenPartialHomeomorph.restrOpen_source _ _ _
  refine ⟨ψ, ⟨?_, ?_, fun y hy => ?_⟩, fun z => rfl, fun y => rfl⟩
  · rw [hs]
    refine ⟨?_, hφ.1, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]; exact ⟨hφ.1, mem_univ _⟩
    · change φ x ∈ U; rw [hφ.2.1]; exact h0
  · change Γ.G (w, φ x) = 0
    rw [hφ.2.1, Γ.zero w hw]
  · rw [hs] at hy
    obtain ⟨a1, a2⟩ := hφ.2.2 y hy.2.1
    have a3 : HasDerivAt (fun z => Γ.G (w, z)) (deriv (fun z => Γ.G (w, z)) (φ y)) (φ y) := (hU hy.2.2).hasDerivAt
    have a4 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z => Γ.G (w, z)) (φ y) _ := (a3.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
    have a5 := a4.comp y a1.hasMFDerivAt
    refine ⟨a5.mdifferentiableAt, fun v => ?_⟩
    have a6 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ψ y = _ := a5.mfderiv
    rw [a6]
    have a7 := a2 v
    change (show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y (X.j.J y v)) * deriv (fun z => Γ.G (w, z)) (φ y) = Complex.I * ((show ℂ from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y v) * deriv (fun z => Γ.G (w, z)) (φ y))
    exact (congrArg (· * deriv (fun z => Γ.G (w, z)) (φ y)) a7).trans (mul_assoc _ _ _)

/-- **The straightening at one end of a building**, for large `L`. -/
theorem NodedSurface.EndRep.eventually_strDom [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {X : NodedSurface} {k : ℕ} {δ : ℝ} {ε : ℤ} (G : StdLoop C P) (hk : 3 ≤ k) {a : X.S → ℝ} {u : X.S → Q} {φ : OpenPartialHomeomorph X.S ℂ}
    {x : X.S} (hφ : X.IsHolChart φ x) (ha : ∀ᶠ y in 𝓝[≠] x, ContinuousAt a y) (hu : ∀ᶠ y in 𝓝[≠] x, ContinuousAt u y) {c : ℝ} {γ : EmbeddedLoop E Q} (hγ : γ ∈ P.reps) (h : X.EndRep k δ (ε : ℝ) P a u φ c γ) :
    ∃ m : S¹, ∀ η > 0, ∀ᶠ L in atTop, StrDom G ε L (fun p => (a (X.polar φ p), u (X.polar φ p))) ∧ |sliceMean L (fun p => (a (X.polar φ p), u (X.polar φ p))) - ε * P.T * L - c| < η ∧
      ‖slicePhase G ε L (fun p => (a (X.polar φ p), u (X.polar φ p))) - m‖ < η ∧ ∀ p : ℝ × ℝ, L + 1 ≤ p.1 → p.1 ≤ L + 3 →
        joinVal G ε L (fun p => (a (X.polar φ p), u (X.polar φ p))) p ∈ C.tube ∧ ‖joinVal G ε L (fun p => (a (X.polar φ p), u (X.polar φ p))) p - C.emb (u (X.polar φ p))‖ < η := by
  obtain ⟨m, hm⟩ := (P.mem_reps_iff G.mem).1 hγ
  obtain ⟨s₁, h1⟩ := hφ.continuousAt_read ha
  obtain ⟨s₂, h2⟩ := hφ.continuousAt_read hu
  have e1 : ∀ t : ℝ, γ.1 (((ε : ℝ) * P.k * t : ℝ) : S¹) = G.γ.1 ((ε * P.k : ℤ) • (t : S¹) + m) := fun t => by
    rw [hm, ← AddCircle.coe_zsmul, zsmul_eq_mul]; push_cast; rfl
  have cγ : Continuous fun t : ℝ => γ.1 (((ε : ℝ) * P.k * t : ℝ) : S¹) := NodedSurface.continuous_param γ _
  refine ⟨m, fun η hη => SFT.eventually_strDom G ε (S₀ := max s₁ s₂) (fun p hp => ((h1 p ((le_max_left _ _).trans hp)).prodMk (h2 p ((le_max_right _ _).trans hp))).continuousWithinAt)
    (fun s _ t => by simp only [X.polar_add_one]) (fun η hη => ?_) hη⟩
  obtain ⟨S₁, b1⟩ := SFT.eventually_lt_of_end hk h.a_cls hη
  obtain ⟨S₂, b2⟩ := h.eventually_mem hk (W := fun t => {q | ‖C.emb q - C.emb (γ.1 (((ε : ℝ) * P.k * t : ℝ) : S¹))‖ < η})
    (isOpen_lt (((C.isEmb.contMDiff.continuous.comp continuous_snd).sub (C.isEmb.contMDiff.continuous.comp (cγ.comp continuous_fst))).norm) continuous_const) (fun t => by
      have : γ.1 (((ε : ℝ) * P.k * (t + 1) : ℝ) : S¹) = γ.1 (((ε : ℝ) * P.k * t : ℝ) : S¹) := by
        rw [e1, e1, AddCircle.coe_add_period]
      simp only [this]) (fun t => by change ‖_ - _‖ < η; rwa [sub_self, norm_zero])
  refine ⟨max S₁ S₂, fun p hp => ⟨b1 p ((le_max_left _ _).trans hp), ?_⟩⟩
  rw [← e1]
  exact b2 p ((le_max_right _ _).trans hp)

end OneEnd

/-! ## 2. The ends of a family -/

section Family

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}
  {𝓕 : BuildingFamily B P F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {c : I} {OΛ : Set (Λ × (𝓕.T.F c).𝔡.E)}
  {D : NodalDiscs (Y c) (Λ × (𝓕.T.F c).𝔡.E) OΛ} {τ₀ : Λ} (S : VaryGluing (𝓕.T.F c) D τ₀) {v₀ : (ZSp δ hB N) 0}

theorem center_glueReg (v₀ : (ZSp δ hB N) 0) : GlueReg (𝓕.pZero N hB v₀).1 := .of_mem (mem_glueDom_zero (a := 0) (fun e => (norm_zero (E := ℂ)).trans_lt (by norm_num)) v₀)

theorem center_famPar (v₀ : (ZSp δ hB N) 0) : ∀ c, 𝓕.famPar (𝓕.pZero N hB v₀) c ∈ (𝓕.T.F c).O := fun c => by rw [𝓕.famPar_zero]; exact (𝓕.T.F c).zero_mem

/-- **At the centre the map `u_z` is the map of the parameter `v₀`.** -/
theorem splitVal_center (hβ : IsCutoff β) {q : (Y c).S} (hn : (⟨c, q⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) {i : Fin (B.top + 1)} (hi : i = flo hB ⟨c, q⟩) :
    splitVal L β S i (τ₀, 𝓕.pZero N hB v₀) q = mapOf δ 𝓕.𝔅 L hB v₀ ⟨c, q⟩ := by
  subst hi
  have h0 := 𝓕.famPar_zero (N := N) (hB := hB) v₀ c
  have hnod : ∀ x : nodalPts (Y c), q ≠ x.1 := fun x h => hn (Or.inr (mem_nodalPts_sigma.2 (h ▸ x.2)))
  obtain ⟨r₀, hr, hr1, hr2⟩ := exists_small_radius (𝓕.T.F c).𝒟 hnod
  obtain ⟨θ, t1, -, t3⟩ := S.core r₀ hr hr1
  have hq : ∀ x, q ∉ (𝓕.T.F c).𝒟.disk x r₀ := fun x h => hr2 x (disk_subset_cdisk _ _ h)
  have ev := (eventually_splitVal (L := L) (β := β) S hβ (center_glueReg v₀) (center_famPar v₀) h0).self_of_nhds
  have e0 : splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀) = (τ₀, 0) := Prod.ext rfl h0
  have h1 := t1.self_of_nhds q hq
  rw [t3.self_of_nhds rfl q hq, ← e0] at h1
  rw [ev.2.2.2 _ _ _ h1.2.2.1 h1.2.2.2.1]
  exact (Perturbation.eventually_repVal_eq (𝔅 := 𝓕.𝔅) (L := L) (hB := hB) hβ (Z := Unit) (x := fun _ => (𝓕.pZero N hB v₀).1) (z₀ := ()) (v₀ := v₀) continuousAt_const rfl (c := c) (q := fun _ => q) continuousAt_const hn (f := flo hB ⟨c, q⟩) rfl).self_of_nhds

variable {C : StdChoice E Q} {Θ : RN N → RN C.N}

variable (L β C Θ) in
/-- **The map `u_z` in the coordinate `h_x`**, with values in `ℝ × Q`. -/
def cutVal (i : Fin (B.top + 1)) (x : nodalPts (Y c)) (z : Λ × (𝓕.PSp N hB) 0) (ζ : ℂ) : ℝ × Q :=
  ((splitVal L β S i z ((𝓕.T.F c).𝒟.pt x ((D.Γ' x).G ((z.1, S.v (splitPar 𝓕 c z)), ζ)))).1, C.ret (Θ (splitVal L β S i z ((𝓕.T.F c).𝒟.pt x ((D.Γ' x).G ((z.1, S.v (splitPar 𝓕 c z)), ζ)))).2))

theorem parO_center_mem : (τ₀, S.v (τ₀, 0)) ∈ OΛ ∧ S.v (τ₀, 0) = 0 := ⟨S.mem.self_of_nhds.1, (S.ident.self_of_nhds rfl).2⟩

/-- The points of a disc are neither punctures nor nodal points. -/
theorem pt_notMem (hB : B.IsBuilding 3 (δ.δ 0).δ) (x : nodalPts (Y c)) {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1) : (⟨c, (𝓕.T.F c).𝒟.pt x z⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts ∧
    flo hB ⟨c, (𝓕.T.F c).𝒟.pt x z⟩ = flo hB ⟨c, x.1⟩ := by
  have hd : 𝓕.𝔅.𝒟 c = (𝓕.T.F c).𝒟 := 𝓕.discs c
  refine ⟨?_, by rw [← hd]; exact flo_pt 𝓕.𝔅 x hz1 hB⟩
  obtain ⟨q, rfl⟩ := General.exists_expPolar hz
  have hq : 0 ≤ q.1 := by
    rw [General.norm_expPolar', Real.exp_le_one_iff] at hz1
    nlinarith [Real.pi_pos]
  rintro (h | h)
  · have h1 := pt_notMem_punct 𝓕.𝔅 x hq hB
    rw [hd] at h1
    exact h1 h
  · have h1 : (𝓕.T.F c).𝒟.pt x (expPolar q) ∈ nodalPts (Y c) := mem_nodalPts_sigma.1 h
    have h2 : x = ⟨_, h1⟩ := eq_of_mem (𝒟 := (𝓕.T.F c).𝒟) (pt_mem_cdisk hz1 hz1) (self_mem_cdisk ⟨_, h1⟩ zero_le_one)
    have h3 := congrArg ((𝓕.T.F c).𝒟.chart x) (congrArg Subtype.val h2)
    exact hz ((chart_pt hz1).symm.trans (h3.symm.trans ((𝓕.T.F c).𝒟.zero x)))

/-- **The values at the centre**: `(a, u)` of the building at the point with the coordinate `h_x = ζ`. -/
theorem cutVal_center (hβ : IsCutoff β) (h₀ : IsCenter 𝓕.𝔅 L v₀) (hΘ : ∀ q, Θ (L.emb q) = C.emb q) (x : nodalPts (Y c)) {ζ : ℂ} (hζ : ζ ≠ 0) (hζ1 : ‖ζ‖ ≤ 1) :
    Θ (splitVal L β S (flo hB ⟨c, x.1⟩) (τ₀, 𝓕.pZero N hB v₀) ((𝓕.T.F c).𝒟.pt x ((D.Γ' x).G ((τ₀, S.v (splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀))), ζ)))).2 = C.emb (B.u ⟨c, (𝓕.T.F c).𝒟.pt x ((D.Γ' x).G ((τ₀, S.v (τ₀, 0)), ζ))⟩) ∧
    cutVal L β S C Θ (flo hB ⟨c, x.1⟩) x (τ₀, 𝓕.pZero N hB v₀) ζ =
      (B.a ⟨c, (𝓕.T.F c).𝒟.pt x ((D.Γ' x).G ((τ₀, S.v (τ₀, 0)), ζ))⟩, B.u ⟨c, (𝓕.T.F c).𝒟.pt x ((D.Γ' x).G ((τ₀, S.v (τ₀, 0)), ζ))⟩) := by
  have e0 : splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀) = (τ₀, 0) := Prod.ext rfl (𝓕.famPar_zero v₀ c)
  have hw := (parO_center_mem S).1
  have h1 := pt_notMem (𝓕 := 𝓕) hB x ((D.Γ' x).ne_zero _ hw ζ hζ) ((D.Γ' x).norm_le_one hw hζ1)
  have h2 := (splitVal_center (L := L) S hβ h1.1 h1.2.symm).trans (h₀.1 _ fun h => h1.1 (Or.inl h))
  have h3 : Θ (splitVal L β S (flo hB ⟨c, x.1⟩) (τ₀, 𝓕.pZero N hB v₀) ((𝓕.T.F c).𝒟.pt x ((D.Γ' x).G ((τ₀, S.v (splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀))), ζ)))).2 = C.emb (B.u ⟨c, (𝓕.T.F c).𝒟.pt x ((D.Γ' x).G ((τ₀, S.v (τ₀, 0)), ζ))⟩) := by
    rw [e0, h2, hΘ]
  refine ⟨h3, Prod.ext ?_ ?_⟩
  · change (splitVal L β S _ _ _).1 = _
    rw [e0, h2]
  · change C.ret _ = _
    rw [h3, C.ret_emb]

/-- **The maps `cutVal` are sc-smooth** near all `ζ ≠ 0` of the closed disc. -/
theorem scAt_cutVal {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w} (hβ : IsCutoff β) (h₀ : IsCenter 𝓕.𝔅 L v₀) (hΘs : ContDiff ℝ ∞ Θ) (hΘ : ∀ q, Θ (L.emb q) = C.emb q) (hOΛ : IsOpen OΛ) (x : nodalPts (Y c))
    {O : Set (Λ × (𝓕.PSp N hB) 0)} (hO : IsOpen O) (hO₀ : (τ₀, 𝓕.pZero N hB v₀) ∈ O)
    (hθ : IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const (Λ × (𝓕.T.F c).𝔡.E)) O fun z => (z.1, S.v (splitPar 𝓕 c z))) {ζ : ℂ} (hζ : ζ ≠ 0) (hζ1 : ‖ζ‖ ≤ 1) :
    ScAt (X := 𝓕.TSp Λ N hB) w w0 wmono (fun z ζ => (((cutVal L β S C Θ (flo hB ⟨c, x.1⟩) x z ζ).1, C.emb (cutVal L β S C Θ (flo hB ⟨c, x.1⟩) x z ζ).2) : Tgt C.N)) (τ₀, 𝓕.pZero N hB v₀) ζ := by
  have e0 : splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀) = (τ₀, 0) := Prod.ext rfl (𝓕.famPar_zero v₀ c)
  have hw := (parO_center_mem S).1
  have hz0 := (D.Γ' x).ne_zero _ hw ζ hζ
  have hz1 := (D.Γ' x).norm_le_one hw hζ1
  have h1 := pt_notMem (𝓕 := 𝓕) hB x hz0 hz1
  have k1 := surfScAt_splitVal (L := L) (w := w) (w0 := w0) (wmono := wmono) S (j := id) (q₀ := (𝓕.T.F c).𝒟.pt x ((D.Γ' x).G ((τ₀, S.v (τ₀, 0)), ζ))) hβ (center_glueReg v₀) (center_famPar v₀) (𝓕.famPar_zero v₀ c)
    (Eventually.of_forall fun _ => contMDiffAt_id) (by have h7 := mfderiv_id (I := 𝓘(ℝ, E2)) (x := (𝓕.T.F c).𝒟.pt x ((D.Γ' x).G ((τ₀, S.v (τ₀, 0)), ζ))); exact h7 ▸ injective_id) h1.1 h1.2.symm
  have k2 := scAt_symm (X := 𝓕.TSp Λ N hB) ((𝓕.T.F c).𝒟.hol x) (mem_target hz1) k1
  have k3 := k2.comp (P := Λ × (𝓕.T.F c).𝔡.E) hO hO₀ hθ (z₀ := ζ) (G := (D.Γ' x).G) (by
    rw [e0]
    exact (continuousAt_fst (p := ((τ₀, S.v (τ₀, 0)), ζ))).eventually (hOΛ.mem_nhds hw) |>.mono fun y hy => (D.Γ' x).smooth _ hy _) (by rw [e0]) (by rw [e0]; exact (D.Γ' x).imm _ hw ζ)
  have hΦ : ∀ y : ((Λ × (𝓕.T.F c).𝔡.E) × ℂ) × Tgt N, Θ y.2.2 ∈ C.tube → ContDiffAt ℝ ∞ (fun y : ((Λ × (𝓕.T.F c).𝔡.E) × ℂ) × Tgt N => ((y.2.1, C.emb (C.ret (Θ y.2.2))) : Tgt C.N)) y := fun y hy => by
    have a1 : ContDiffAt ℝ ∞ (fun u => C.emb (C.ret u)) (Θ y.2.2) := contMDiffAt_iff_contDiffAt.1 (C.isEmb.contMDiff.contMDiffAt.comp _ ((C.contMDiffOn_ret _ hy).contMDiffAt (C.isOpen_tube.mem_nhds hy)))
    exact (contDiffAt_fst.comp y contDiffAt_snd).prodMk (ContDiffAt.comp (g := fun u => C.emb (C.ret u)) (f := fun y : ((Λ × (𝓕.T.F c).𝔡.E) × ℂ) × Tgt N => Θ y.2.2) y a1 (hΘs.contDiffAt.comp y (contDiffAt_snd.comp y contDiffAt_snd)))
  refine (k3.smooth hO hO₀ hθ (Φ := fun y => ((y.2.1, C.emb (C.ret (Θ y.2.2))) : Tgt C.N)) ?_)
  have c1 : Continuous fun y : ((Λ × (𝓕.T.F c).𝔡.E) × ℂ) × Tgt N => Θ y.2.2 := hΘs.continuous.comp (continuous_snd.comp continuous_snd)
  refine (c1.continuousAt.eventually (C.isOpen_tube.mem_nhds ?_)).mono hΦ
  have h5 := (cutVal_center (L := L) (C := C) (Θ := Θ) S hβ h₀ hΘ x hζ hζ1).1
  exact (congrArg (· ∈ C.tube) h5).mpr (C.mem_tube _)

/-- The parameters `(τ, v')` of the coordinates are sc-smooth near the centre. -/
theorem exists_isScSmooth_discPar (v₀ : (ZSp δ hB N) 0) : ∃ O : Set (Λ × (𝓕.PSp N hB) 0), IsOpen O ∧ (τ₀, 𝓕.pZero N hB v₀) ∈ O ∧ (∀ z ∈ O, GlueReg z.2.1) ∧
    IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const (Λ × (𝓕.T.F c).𝔡.E)) O fun z => (z.1, S.v (splitPar 𝓕 c z)) := by
  have e0 : splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀) = (τ₀, 0) := Prod.ext rfl (𝓕.famPar_zero v₀ c)
  obtain ⟨U, hUs, hU, hU₀⟩ := _root_.mem_nhds_iff.1 S.smooth
  have cs := (continuousAt_splitPar (Λ := Λ) (c := c) (τ₀ := τ₀) (center_glueReg (𝓕 := 𝓕) v₀).mem).tendsto
  rw [e0] at cs
  have hg : ∀ᶠ z : Λ × (𝓕.PSp N hB) 0 in 𝓝 (τ₀, 𝓕.pZero N hB v₀), GlueReg z.2.1 := ((continuous_fst.comp continuous_snd).tendsto (τ₀, 𝓕.pZero N hB v₀)).eventually (center_glueReg v₀).eventually
  obtain ⟨O, hOs, hO, hO₀⟩ := _root_.mem_nhds_iff.1 (hg.and (cs.eventually (hU.mem_nhds hU₀)))
  have hd := isScDomain_open (X := 𝓕.TSp Λ N hB) hO
  refine ⟨O, hO, hO₀, fun z hz => (hOs hz).1, ?_⟩
  exact isScSmooth_contDiffOn_comp hd (isScSmooth_splitPar hO fun z hz => (hOs hz).1) hU (g := fun y : Λ × (𝓕.T.F c).Param => (y.1, S.v y))
    (fun y hy => (contDiffAt_fst.prodMk (ContDiffAt.comp (g := Prod.snd) (f := fun y => (S.b y, S.v y)) y contDiffAt_snd (show ContDiffAt ℝ ∞ (fun y => (S.b y, S.v y)) y from hUs hy))).contDiffWithinAt) fun z hz => (hOs hz).2

/-- **The straightened end at a cut.** Let `x` be a nodal point of `Y_c` at an interface, with the sign `ε` and the orbit `P`. For all large `ℓ` the maps `ρ_ℓ(u_z)`, straightened in the coordinate `h_x`, are sc-smooth in `z = (τ, p)` near the centre
and all points `ζ ≠ 0` of the closed disc, in the fixed coordinate `ζ`, and they are orbit cylinders plus a remainder in `H^{3,δ}`, with sc-smooth constants and remainder. -/
theorem exists_cutEnd [T2Space Q] {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w} (hw2 : ∀ m, w m < 2 * Real.pi) (hβ : IsCutoff β) (h₀ : IsCenter 𝓕.𝔅 L v₀) (hΘs : ContDiff ℝ ∞ Θ) (hΘ : ∀ q, Θ (L.emb q) = C.emb q) (hOΛ : IsOpen OΛ) (x : nodalPts (Y c))
    {ε : ℤ} (hε : (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ B.posAll ∧ ε = 1 ∨ (⟨c, x.1⟩ : (NodedSurface.sigma Y).S) ∈ B.negAll ∧ ε = -1) {P₁ : orbits H} (hP : B.orbit ⟨c, x.1⟩ = some P₁) (G : StdLoop C P₁.1)
    {N' : ℕ} {e : Q → RN N'} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N') ∞ e) :
    ∀ᶠ ℓ : ℝ in atTop, ∃ O : Set (Λ × (𝓕.PSp N hB) 0), IsOpen O ∧ (τ₀, 𝓕.pZero N hB v₀) ∈ O ∧ (∀ z ∈ O, StrDom G ε ℓ fun p => cutVal L β S C Θ (flo hB ⟨c, x.1⟩) x z (expPolar p)) ∧
      (∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 1 → ScAt (X := 𝓕.TSp Λ N hB) w w0 wmono (fun z ζ => (((orbRhoZ G ε ℓ (cutVal L β S C Θ (flo hB ⟨c, x.1⟩) x z) ((D.Γ x).G ((z.1, S.v (splitPar 𝓕 c z)), ζ))).1,
        e (orbRhoZ G ε ℓ (cutVal L β S C Θ (flo hB ⟨c, x.1⟩) x z) ((D.Γ x).G ((z.1, S.v (splitPar 𝓕 c z)), ζ))).2) : Tgt N')) (τ₀, 𝓕.pZero N hB v₀) ζ) ∧
      ∃ (k m : Λ × (𝓕.PSp N hB) 0 → ℝ) (h : Λ × (𝓕.PSp N hB) 0 → (posSc N' w w0 wmono) 0), IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const ℝ) O k ∧ IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const ℝ) O m ∧ IsScSmooth (E := 𝓕.TSp Λ N hB) O h ∧
        ∀ z ∈ O, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (((orbRhoZ G ε ℓ (cutVal L β S C Θ (flo hB ⟨c, x.1⟩) x z) ((D.Γ x).G ((z.1, S.v (splitPar 𝓕 c z)), expPolar p))).1,
          e (orbRhoZ G ε ℓ (cutVal L β S C Θ (flo hB ⟨c, x.1⟩) x z) ((D.Γ x).G ((z.1, S.v (splitPar 𝓕 c z)), expPolar p))).2) : Tgt N') =
            stdEnd (fun t => e (G.γ.1 (t : AddCircle (1 : ℝ)))) (ε * P₁.1.T) (ε * P₁.1.k) (k z) (m z) p + halfP (h z) (upP p) := by
  have hw := (parO_center_mem S).1
  obtain ⟨O, hO, hO₀, -, hθ⟩ := exists_isScSmooth_discPar S v₀
  have e0 : S.v (splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀)) = S.v (τ₀, 0) := by rw [show splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀) = (τ₀, 0) from Prod.ext rfl (𝓕.famPar_zero v₀ c)]
  -- the building at the end
  set z₀ : (NodedSurface.sigma Y).S := ⟨c, x.1⟩ with hz₀
  have hpu : z₀ ∈ B.punct := hε.elim (fun h => Or.inl h.1) fun h => Or.inr h.1
  have hE : (NodedSurface.sigma Y).HasEnd 3 ((δ.δ 0).δ (some P₁)) (ε : ℝ) P₁.1 B.a B.u z₀ := by
    rcases hε with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · simpa using hB.end_pos z₀ h P₁ hP
    · simpa using hB.end_neg z₀ h P₁ hP
  have hεs : IsEndSign (ε : ℝ) := by rcases hε with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [IsEndSign]
  have hev := hB.eventually_punct z₀
  have ha : ∀ᶠ y in 𝓝[≠] z₀, ContinuousAt B.a y := hev.mono fun y hy => (hB.continuousAt hy.1).1
  have hu : ∀ᶠ y in 𝓝[≠] z₀, ContinuousAt B.u y := hev.mono fun y hy => (hB.continuousAt hy.1).2
  obtain ⟨ψ, hψ, hψ1, -⟩ := exists_familyDiscChart (𝓕.𝔅.chart_hol z₀) (Γ := D.Γ x) (Γ' := D.Γ' x) hw (D.right x _ hw) (D.left x _ hw)
  obtain ⟨cc, γ, hγ, hrep⟩ := hE.read hεs (by norm_num) ((δ.δ 0).pos _).le ((δ.δ 0).lt _) ha hu hψ
  obtain ⟨m₀, hm₀⟩ := hrep.eventually_strDom G le_rfl hψ ha hu hγ
  have hpol : ∀ p : ℝ × ℝ, 0 ≤ p.1 → (B.a ((NodedSurface.sigma Y).polar ψ p), B.u ((NodedSurface.sigma Y).polar ψ p)) = cutVal L β S C Θ (flo hB ⟨c, x.1⟩) x (τ₀, 𝓕.pZero N hB v₀) (expPolar p) := fun p hp => by
    have h1 : (NodedSurface.sigma Y).polar ψ p = ⟨c, (𝓕.T.F c).𝒟.pt x ((D.Γ' x).G ((τ₀, S.v (τ₀, 0)), expPolar p))⟩ := by
      obtain ⟨q, hq⟩ := General.exists_expPolar ((D.Γ' x).ne_zero _ hw _ (expPolar_ne_zero' p))
      have h2 := polar_chart 𝓕.𝔅 x q hB
      have hd : 𝓕.𝔅.𝒟 c = (𝓕.T.F c).𝒟 := 𝓕.discs c
      rw [hd] at h2
      rw [NodedSurface.polar, hψ1, ← hq]
      exact h2
    rw [h1, (cutVal_center (L := L) (C := C) (Θ := Θ) S hβ h₀ hΘ x (expPolar_ne_zero' p) (norm_expPolar_le hp)).2]
  filter_upwards [hm₀ 1 one_pos, eventually_ge_atTop 26] with ℓ a1 hℓ
  obtain ⟨b1, -, -, b4⟩ := a1
  obtain ⟨s1, s2, s3⟩ := slice_congr (G := G) (ε := ε) (L := ℓ) (w := fun p => (B.a ((NodedSurface.sigma Y).polar ψ p), B.u ((NodedSurface.sigma Y).polar ψ p)))
    (w' := fun p => cutVal L β S C Θ (flo hB ⟨c, x.1⟩) x (τ₀, 𝓕.pZero N hB v₀) (expPolar p)) fun t => hpol (ℓ, t) (by simp only; linarith)
  obtain ⟨O₁, hO₁, hx₁, hs, d1, d2, k, m, h, hk, hm, hh, key⟩ := exists_straightEnd (X := 𝓕.TSp Λ N hB) (h0 := w0) (hmono := wmono) hw2 G ε hℓ (v := fun z => cutVal L β S C Θ (flo hB ⟨c, x.1⟩) x z) (x₀ := (τ₀, 𝓕.pZero N hB v₀))
    (fun ζ h1 h2 => scAt_cutVal S hβ h₀ hΘs hΘ hOΛ x hO hO₀ hθ (norm_pos_iff.1 ((Real.exp_pos _).trans_le h1)) h2) hO hO₀ (s3 b1) (fun p h1 h2 => by
      have h3 := (b4 p h1 h2).1
      have h4 := hpol p (by linarith)
      simp only [joinVal, endCyl, s1, s2] at h3
      have h5 := congrArg Prod.snd h4
      simp only at h5
      rw [h5] at h3
      exact h3) (D.Γ x) hOΛ hθ (by simp only [e0]; exact hw) he
  exact ⟨O₁, hO₁, hx₁, d1, d2, k, m, h, hk, hm, hh, key⟩

end Family

end SFT
