import SFT.Orientation.GluedLineLimit
import SFT.Orientation.CentreEmbedding
import SFT.Orientation.CentreForms
import SFT.Orientation.FaceCentreRead
import SFT.Orientation.BuildingSplit

/-!
# The operator at a building with several floors, on the sections with equal constants

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.7 and 6.2.1; HWZ, *Applications of Polyfold Theory I* (Memoirs AMS 1179), §4.4.

Let `X` be a chart centred at a building with several floors and without nodes, and `T'` the linearization of the filled section at the centre with the term of the change of the fibres (`FaceChart.floorOp` at `0`). A direction which changes neither the gluing parameters nor the complex structure, and has equal constants in `ℝ` at both ends of each interface pair and a constant
twist, is a section `W` along the map of the building. On these directions `T'` is the linearized Cauchy–Riemann operator of the floors, without a compact term. The variables of the floors are the constants at the punctures and the decaying section of `W` itself.

* `IsSmoothCylMap.pull_lc`: the pull back of a map by an isomorphism, up to a locally constant function.
* `dTot_kcen`: the field `W` of a direction at the centre.
* **`SecCoord.exists_unip_floors`**: the isomorphism `1 + N`, `N² = 0`, `N` compact, for which `Λ ((1 + N) q)` are the variables of the field `W` of `q`; it does not change `r`, `v` and the constants.
* **`FaceChart.floorOp_centre`**: `T' q` is the operator of the floors at the variables `Λ ((1 + N) q)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT.Orientation

open SFT SFT.Filler SmallDiskStructure BuildingDisks NodedSurface EndSystem EndBundle ChartData Building
open SFT.Filler.SecCoord
open _root_.SFT.RetractBundle (trRetr)

/-! ## 1. The pull back of a map -/

section Pull

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X Y : NodedSurface} {e : X.Iso Y} {W : EndSystem X} {W' : EndSystem Y}

/-- **The pull back of a map by an isomorphism of the surfaces**, up to a locally constant function in the component in `ℝ`. -/
theorem IsSmoothCylMap.pull_lc (hc : CompatOn e W W') {a : X.S → ℝ} {u : X.S → Q} {a' : Y.S → ℝ} {u' : Y.S → Q} {c : X.S → ℝ} (hl : IsLocallyConstant c) (ha : ∀ y ∉ W.pts, a y = a' (e.φ y) + c y) (hu : ∀ y ∉ W.pts, u y = u' (e.φ y))
    {J : Q → ℝ × E →L[ℝ] ℝ × E} (h : W'.IsSmoothCylMap J a' u') (hD : W.D = ∅) : W.IsSmoothCylMap J a u := by
  have key : ∀ x : X.S, W.IsSmoothCylMap J (fun z => a' (e.φ z) + c x) u := fun x => EndSystem.IsSmoothCylMap.pull hc (c₀ := c x) (fun _ _ => rfl) hu h hD
  refine ⟨fun y hy => ⟨?_, ((key y).smooth y hy).2⟩, fun x hx => ?_, fun x hx hx' => ?_, fun x y hxy => ?_⟩
  · refine ((key y).smooth y hy).1.congr_of_eventuallyEq ?_
    filter_upwards [EndSystem.eventually_notMem hy, hl.eventually_eq y] with z hz hz'
    rw [ha z hz, hz']
  · obtain ⟨φ, A, c₁, q, h1⟩ := (key x).punct x hx
    refine ⟨φ, A, c₁, q, h1.hol, h1.smooth, h1.per, h1.eq, fun k m => ?_, h1.u_cls⟩
    obtain ⟨s, hs⟩ := h1.hol.exists_polar_nhds (hl.eventually_eq x)
    obtain ⟨s', hs'⟩ := h1.hol.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) x)
    refine (h1.a_cls k m).congr (s₁ := max s s') fun p hp => ?_
    rw [ha _ (hs' p ((le_max_right _ _).trans hp)).2, show c (X.polar φ p) = c x from (hs p ((le_max_left _ _).trans hp)).2]
  · rcases hx with hx | ⟨p, hp, -⟩
    · exact absurd hx hx'
    · rw [hD] at hp; exact hp.elim
  · rw [hD] at hxy; exact hxy.elim

end Pull

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-! ## 2. The field of a direction at the centre -/

/-- **The field of a direction at the centre**: the derivative of the field of the parameters and the section. -/
theorem dTot_kcen (C : SecCoord X 𝒜 h) (y : X.Srf.S) (q : (KSrc X 𝒜 h) 0) : dTot C (kcen X 𝒜 h) y q = C.D.dfld 𝒜 y (SecSp.par (secO q)) + SecSp.val (secO q) y := by
  have h1 : secO (kcen X 𝒜 h) = SecSp.cen 𝒜 h X.v₀ := congrArg (fun q : (PSrc X 𝒜 h) 0 => q.1.2.2) (inclK_kcen C)
  rw [dTot_apply, totD, h1, SecSp.par_cen]; rfl

/-- The field of the maps before gluing at the centre. -/
theorem fldA_tanB (C : SecCoord X 𝒜 h) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (q : (KSrc X 𝒜 h) 0) : fldA X.𝓕.𝔅 X.L X.v₀ (C.tanB q).1.2.2 y = dTot C (kcen X 𝒜 h) y q := by
  have h3 := (C.M.scDeriv_spec X.h₀ (kerIncl X 𝒜 h 0 q.1.2.2)).2 y fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  rw [dTot_kcen]
  exact (congrArg (cvT X.N).symm h3).trans ((cvT X.N).symm_apply_apply _)

variable [IsEmpty (FloorNode X.B)]

/-- **The variables of the field of a direction.** There is an isomorphism `1 + N` of the space of the variables of the chart, with `N² = 0` and `N` compact, such that the field of `q` at the centre has the variables `Λ (q + N q)`: the constants at the punctures and the decaying section. `N` changes neither `r` nor `v` nor the constants. -/
theorem _root_.SFT.Filler.SecCoord.exists_unip_floors (C : SecCoord X 𝒜 h) (hl : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) [Fintype (endSystem δ X.hB).Γ] (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u} (hD : CutVanishes D₀ X.condPts) :
    ∃ (N : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0), (∀ q, N (N q) = 0) ∧ IsCompactOperator N ∧ (∀ q, (N q).1.1 = 0 ∧ (N q).2 = 0 ∧ SecSp.par (secO (N q)) = 0) ∧
      ∀ q, ∀ y ∉ (endSystem δ X.hB).pts, dTot C (kcen X 𝒜 h) y q = fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y (X.lamOp 𝒜 h (q + N q)).2 := by
  obtain ⟨ν, hν⟩ := C.D.exists_dfld_sub (𝒜 := 𝒜) (h := h) hl ho D₀
  have hν0 : ∀ n, conV X 𝒜 h (ν n) = 0 := fun n => ChartData.conV_eq_zero_of_vanish fun y hy => by
    have h1 := hν n y (X.condPts_notMem hy)
    rw [C.D.dfld_off 𝒜 (X.condPts_off hy), hD.fields_eq_zero 𝒜 h _ hy, add_zero] at h1
    exact h1.symm
  let c : (KSrc X 𝒜 h) 0 →L[ℝ] ((endSystem δ X.hB).Γ → ℝ × ℝ) := (ContinuousLinearMap.fst ℝ _ _) ∘L (ContinuousLinearMap.snd ℝ X.𝓕.DefPar _) ∘L X.lamOp 𝒜 h
  let ν' : ((endSystem δ X.hB).Γ → ℝ × ℝ) →L[ℝ] (SecX X 𝒜 h) 0 := ν ∘L X.constEquiv.symm.toLinearMap.toContinuousLinearMap
  let N : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0 := (lineOp X 𝒜 h 0) ∘L ν' ∘L c
  have hl : ∀ q, X.lamOp 𝒜 h (N q) = (0, (0, ν' (c q))) := fun q => lamOp_lineB (hν0 _)
  have hN : ∀ q, N (N q) = 0 := fun q => by
    have h1 : c (N q) = 0 := congrArg (fun w : DomX X 𝒜 h => w.2.1) (hl q)
    change lineOp X 𝒜 h 0 (ν' (c (N q))) = 0
    rw [h1, map_zero, map_zero]
  have hc : ∀ q, ν' (c q) = ν (SecSp.par (kerIncl X 𝒜 h 0 q.1.2.2)) := fun q => congrArg ν (X.constEquiv.symm_apply_apply _)
  have hs : ∀ q, X.lamOp 𝒜 h (q + N q) = X.lamOp 𝒜 h q + (0, (0, ν (SecSp.par (kerIncl X 𝒜 h 0 q.1.2.2)))) := fun q => by rw [map_add, hl, hc]
  refine ⟨N, hN, isCompactOperator_through ((lineOp X 𝒜 h 0) ∘L ν') c, fun q => ⟨rfl, rfl, congrArg SecSp.par (kerIncl_line (hν0 _))⟩, fun q y hy => ?_⟩
  rw [dTot_kcen, hs, hν _ y hy]
  have h1 : fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y ((X.lamOp 𝒜 h q).2 + (0, ν (SecSp.par (secO q)))) = (SecSp.val (secO q) y + (D₀.fields 𝒜 h).X (X.constEquiv (SecSp.par (secO q))) y) + sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y (ν (SecSp.par (secO q))) := by
    rw [map_add, fullEv_apply, fullEv_apply, map_zero]
    exact congrArg (_ + ·) (add_zero _)
  exact (add_right_comm_sect _ _ _).trans h1.symm

/-! ## 3. The operator -/

section Op

variable {Fc : FibreChange C} {D : X.CRData} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)} (Fch : FaceChart C Fc D 𝒱₀ 𝒰) {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0}

theorem _root_.SFT.FaceChart.par_zero : Fch.par 0 = X.center := by
  rw [FaceChart.par, add_zero, Fch.r.apply_eq_self_of_mem_retract Fch.cen_mem, inclK_kcen C, C.fwd_cen]

variable [Fintype (endSystem δ X.hB).Γ] (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}

set_option maxHeartbeats 1600000 in
/-- The formula for the directions of level `1`, at one point. -/
theorem _root_.SFT.FaceChart.floorOp_centre_one (D₁ : X.FormData) (hf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU Fch.r) fun q => f (kcen X 𝒜 h + q)) (hfs : ∀ p ∈ Fch.r.retract, f p = Fc.A (C.fwd (inclK p)) (D.s (C.fwd (inclK p))))
    {w : (KSrc X 𝒜 h) 1} (hw : IsEq ((KSrc X 𝒜 h).toBase 1 w)) {z : Dom ((endSystem δ X.hB).Γ → ℝ × ℝ) 0 (isMatched_mapBundle 𝒜 h) (le_refl 2)}
    (hz : ∀ y ∉ (endSystem δ X.hB).pts, dTot C (kcen X 𝒜 h) y ((KSrc X 𝒜 h).toBase 1 w) = fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y z) {y : X.Srf.S} (hy : y ∉ (endSystem δ X.hB).pts) (e : E2) :
    evM 𝒜 h y (Fch.floorOp (cxData D₁ 𝒜) f 0 ((KSrc X 𝒜 h).toBase 1 w)) e = evM 𝒜 h y ((floorMapOp 𝒜 h ho D₀ (le_refl 2) 0).1 z) e := by
  have z0 : (KSrc X 𝒜 h).toBase 1 0 = 0 := map_zero _
  have hφ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb := D.proper.contMDiff.mdifferentiable (by simp)
  have hyp : y ∉ X.B.punct := fun h1 => hy ((mem_pts_iff X.hB).2 (Or.inl h1))
  have hym := mid_centre X y hy
  -- the linearization is the projected derivative
  have h0U : (0 : (KSrc X 𝒜 h) 0) ∈ Fch.rc.U := by
    have h1 : (KSrc X 𝒜 h).toBase 1 0 ∈ Fch.rc.U := Fch.zero_mem_rc
    rwa [z0] at h1
  have hr0 : (KSrc X 𝒜 h).toBase 1 0 ∈ (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).retract := by
    have h1 := Fch.rc.apply_mem_retract h0U
    rw [Fch.rc_zero] at h1
    rw [z0]; exact h1
  have hU0 : (KSrc X 𝒜 h).toBase 1 0 ∈ trU Fch.r := Fch.zero_mem_rc
  have hgam : ∀ η, Fch.𝓜.gam (Fch.r (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 0)) η = η := fun η => by
    rw [z0, add_zero, Fch.r.apply_eq_self_of_mem_retract Fch.cen_mem]
    exact Fch.𝓜.gam_fib (u := ⟨kcen X 𝒜 h, Fch.hrO Fch.cen_mem⟩) (Fch.fib_of_r_zero _ kcen_r η)
  have h1 := Fch.floorOp_apply (cxData D₁ 𝒜) hf hfs hr0 (by rw [z0]; exact zero_mem _) (FillData.ofFull _ Fch.scDeriv_rc hgam) rfl rfl (w := (KSrc X 𝒜 h).toBase 1 w) (Fch.scDeriv_rc _)
  rw [h1]
  have hpar : Fch.par ((KSrc X 𝒜 h).toBase 1 0) = X.center := by rw [z0, Fch.par_zero]
  have hpt : Fch.par (ptL 0 w 0) = X.center := by rw [ptL_zero, hpar]
  -- the glued surface at the centre
  obtain ⟨F, hF⟩ := X.exists_isoCenter
  obtain ⟨c, hc⟩ := F.comm_a
  have hcc : CompatOn F.φ (endSystem δ X.hB) ((X.glued X.center X.center_mem).ends δ) := compatOn_building F
  have hcs := hcc.symm
  have hsy : ∀ x, F.φ.φ (F.φ.symm.φ x) = x := fun x => F.φ.φ_symm_apply x
  have hpp : ∀ x ∉ ((X.glued X.center X.center_mem).ends δ).pts, F.φ.symm.φ x ∉ X.B.punct := fun x hx h1 => hx (by
    have h2 := (hcc.pts _).1 ((mem_pts_iff X.hB).2 (Or.inl h1))
    rwa [hsy] at h2)
  have ha : ∀ x ∉ ((X.glued X.center X.center_mem).ends δ).pts, (X.glued X.center X.center_mem).data.a x = X.B.a (F.φ.symm.φ x) + c (X.B.floor (F.φ.symm.φ x)) := fun x hx => by
    have h2 := hc _ (hpp x hx)
    rw [hsy] at h2; exact h2
  have hu : ∀ x ∉ ((X.glued X.center X.center_mem).ends δ).pts, (X.glued X.center X.center_mem).data.u x = X.B.u (F.φ.symm.φ x) := fun x hx => by
    have h2 := F.comm_u _ (hpp x hx)
    rw [hsy] at h2; exact h2
  have hlc : IsLocallyConstant fun x => c (X.B.floor (F.φ.symm.φ x)) := (X.hB.floor_const.comp c).comp_continuous F.φ.symm.φ.continuous
  have hDe : ((X.glued X.center X.center_mem).ends δ).D = ∅ := eq_empty_iff_forall_notMem.2 fun p hp => by
    have h2 : (endSystem δ X.hB).D = ∅ := SFT.endSystem_D_eq_empty
    revert hp
    refine Sym2.ind (fun x x' hp => ?_) p
    have h3 := (hcs.D x x').1 hp
    rw [h2] at h3; exact h3
  have h' : ((X.glued X.center X.center_mem).ends δ).IsSmoothCylMap J.Jtilde (X.glued X.center X.center_mem).data.a (X.glued X.center X.center_mem).data.u := IsSmoothCylMap.pull_lc hcs hlc ha hu h hDe
  -- the projected derivative at the centre
  have hvel : velC Fch 0 w = (C.tanB ((KSrc X 𝒜 h).toBase 1 w)).1.2.2 := congrArg (fun q : X.Sp 0 => q.1.2.2) (Fch.scDeriv_fwd hw.r)
  have hy' : ChartData.pr X.center y ∉ ((X.glued X.center X.center_mem).ends δ).pts := fun h1 => hy ((hcc.pts y).2 (by rwa [hF]))
  have key : ∀ p (hp : p ∈ X.O) (e0 : Fch.par (ptL 0 w 0) = p) {𝒲 : EndSystem (X.glued p hp).dom} (h' : 𝒲.IsSmoothCylMap J.Jtilde (X.glued p hp).data.a (X.glued p hp).data.u), y ∈ (X.𝓕.𝔅.necks X.hB).mid (hatPar p.1) → ChartData.pr p y ∉ 𝒲.pts →
      crdL X.N (evF 0 y ((cxData D₁ 𝒜).model.gam p (scDeriv (E := KSrc X 𝒜 h) (F := X.Fm) (trU Fch.r) (fun q => D.s (Fch.par q)) 0 ((KSrc X 𝒜 h).toBase 1 w))) (chP X p y e)) =
        upC 𝒜.aP 𝒜.aK (glW X p y).2 ((mapBundle 𝒜 h').cr (mapTerm 𝒜 (X.glued p hp).data.a (X.glued p hp).data.u) (gVel X p (velC Fch 0 w)) (ChartData.pr p y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p) y e)) := by
    rintro _ hp rfl 𝒲 h' hm hn
    exact Fch.gam_deriv hU0 hw D₁ h' hy hm hn e
  have h2 := key X.center X.center_mem hpt h' hym hy'
  -- the operator of the glued map is the one of the building
  have hvals : ∀ x ∉ ((X.glued X.center X.center_mem).ends δ).pts, gVel X X.center (velC Fch 0 w) x = fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) (F.φ.symm.φ x) z := fun x hx => by
    have k1 : F.φ.symm.φ x ∉ (endSystem δ X.hB).pts := fun h1 => hx ((hcs.pts x).2 h1)
    have k2 := gVel_eq_fldA X.center_mem k1 (fun i _ _ _ h => absurd (BuildingFamily.glPar_zero X.v₀ i.1) h) (velC Fch 0 w)
    rw [← hF, hsy] at k2
    rw [k2, ← hz _ k1, hvel]
    exact fldA_tanB C k1 _
  have hdiff : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) (fun y => fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y z) y :=
    (mdiff_sev (isMatched_mapBundle 𝒜 h) (le_refl 2) (Nat.le_succ 2) 0 z.2 hy).add (((D₀.fields 𝒜 h).smooth z.1 y hy).mdifferentiableAt (by simp))
  have al := along_map hcs 𝒜 hlc ha hu h' h
  have hFy : F.φ.symm.φ (ChartData.pr X.center y) = y := by rw [← hF]; exact F.φ.symm_φ_apply y
  have h3 := hcs.cr_comp al.P al.K al.A (f := gVel X X.center (velC Fch 0 w)) (g := fun y => fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y z) (y := ChartData.pr X.center y) hvals (fun _ => by rw [hFy]; exact hdiff)
    (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) y e)
  rw [h3] at h2
  have hDy : F.φ.symm.D (ChartData.pr X.center y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) y e) = e := by
    rw [← D_centre X hF, ← hF]; exact F.φ.D_symm_apply y e
  rw [hDy, hFy] at h2
  -- the operator of the floors
  have h4 : (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (fun y => fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y z) y = evM 𝒜 h y ((floorMapOp 𝒜 h ho D₀ (le_refl 2) 0).1 z) :=
    ((D₀.fields 𝒜 h).crFull_ev (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (le_refl 2) 0 z.1 z.2 y).symm
  rw [h4] at h2
  -- the values of the change of the fibres
  set ξ := scDeriv (E := KSrc X 𝒜 h) (F := X.Fm) (trU Fch.r) (fun q => D.s (Fch.par q)) 0 ((KSrc X 𝒜 h).toBase 1 w) with hξ
  have hk : (cxData D₁ 𝒜).model.gam X.center ξ ∈ D.model.fib ⟨X.center, X.center_mem⟩ := by
    have k1 := (cxData D₁ 𝒜).model.gam_mem ((cxData D₁ 𝒜).model.mem_U X.center_mem) ξ
    refine mem_fib_congr (cxData D₁ 𝒜) D.toFormData ⟨X.center, X.center_mem⟩ _ ?_
    rw [RetractBundle.mem_fib] at k1 ⊢
    simpa only [(cxData D₁ 𝒜).model.base_eq X.center_mem] using k1
  let k : X.Fm.levelSub (D.model.fib ⟨X.center, X.center_mem⟩) 0 := ⟨_, (SetLike.ext_iff.1 (ScBanach.levelSub_zero (E := X.Fm) _) _).2 hk⟩
  rw [hpar]
  have h5 := value_centre Fc D k hy e
  refine h5.trans ?_
  set om := D.fibreEquiv₀ ⟨X.center, X.center_mem⟩ (m := 0) (Nat.zero_le 1) k with hom
  have h6 := D.fibreEquiv_apply ⟨X.center, X.center_mem⟩ (m₀ := 0) (m := 0) Building.isLevel_zero (Nat.zero_le 1) k hym e
  have hu0 := u_centre X hyp
  have hw0 : wC X X.center y = emC X.L (X.B.u y) := by
    rw [← hu0]; exact (congrArg (crdN X.N) (emb_glueQ (X.𝓕.agrees_parO X.center) (wAt_mem X.center_mem y hy (mid_subset_kept X.𝓕.𝔅 X.hB (mem_hatDom X.center_mem) hym)))).symm
  have h7 : evF 0 y k.1 (chP X X.center y e) = embC X.L.emb J.Jtilde (X.B.u y) (om.1 (ChartData.pr X.center y) (MultiDisks.D X.𝓕.𝔅.𝒟 (gluePar X.center.1) (X.𝓕.agrees_parO X.center) y e)) := by
    rw [← hu0]; exact h6.symm
  have h8 := (congrArg (crdL X.N) h7).symm.trans h2
  rw [crdL_embC hφ 𝒜, glW_snd, hw0] at h8
  have h9 := (Prod.mk.inj h8).1
  have h10 : 𝒜.aP (emC X.L (X.B.u y)) (evM 𝒜 h y ((floorMapOp 𝒜 h ho D₀ (le_refl 2) 0).1 z) e) = evM 𝒜 h y ((floorMapOp 𝒜 h ho D₀ (le_refl 2) 0).1 z) e := ((mapBundle 𝒜 h).ev_mem_forms _).1.proj hy e
  exact (𝒜.aP_tv _ _).symm.trans (h9.trans h10)

/-- **The operator at a building with several floors on the sections with equal constants.** Let `N` be a map as in `exists_unip_floors`. For all directions `w` without a change of the domain the linearization at the centre, with the term of the change of the fibres, is the linearized Cauchy–Riemann operator of the floors at the variables `Λ (w + N w)` of the field of `w`. -/
theorem _root_.SFT.FaceChart.floorOp_centre (D₁ : X.FormData) (hf : IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU Fch.r) fun q => f (kcen X 𝒜 h + q)) (hfs : ∀ p ∈ Fch.r.retract, f p = Fc.A (C.fwd (inclK p)) (D.s (C.fwd (inclK p))))
    {N : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0} (hN : ∀ q, ∀ y ∉ (endSystem δ X.hB).pts, dTot C (kcen X 𝒜 h) y q = fullEv 0 (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) (le_refl 2) y (X.lamOp 𝒜 h (q + N q)).2) {w : (KSrc X 𝒜 h) 0} (hw : IsEq w) :
    Fch.floorOp (cxData D₁ 𝒜) f 0 w = (floorMapOp 𝒜 h ho D₀ (le_refl 2) 0).1 (X.lamOp 𝒜 h (w + N w)).2 := by
  let T' : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0 := (floorMapOp 𝒜 h ho D₀ (le_refl 2) 0).1 ∘L (ContinuousLinearMap.snd ℝ X.𝓕.DefPar _) ∘L X.lamOp 𝒜 h ∘L (ContinuousLinearMap.id ℝ _ + N)
  refine IsEq.eq_of_level_one (T := Fch.floorOp (cxData D₁ 𝒜) f 0) (T' := T') (fun w₁ hw₁ => ?_) hw
  refine (mapBundle 𝒜 h).ev_inj (hℓ := le_rfl) fun y => ?_
  by_cases hy : y ∈ (endSystem δ X.hB).pts
  · rw [ev_of_pt hy, ev_of_pt hy]
  · exact ContinuousLinearMap.ext fun e => Fch.floorOp_centre_one ho D₁ hf hfs hw₁ (hN _) hy e

end Op

end SFT.Orientation
