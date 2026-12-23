import GWMemoir.P1Kx2

/-!
# The coordinate change and the fibre maps near a nodal centre, on the sc-Banach space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and §4.4.

For one node and any tree chart `C` the coordinate change `F` of `GWMemoir.p1kj_two_amb` and the
fibre maps of `GWMemoir.p1kw_maps` are combined on the sc-Banach space of the points `(a, η)`.  The
marked points do not occur.

* `P1kxAmb`: the maps and their properties at the points of a small splicing core;
* **`p1kx_exists_amb`**: they exist.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

section Amb

variable (C : NTChart sphTree2 ntCentre2) (X : P1kwG) (L : LocalAddition E2 S2)
  (u : twoSpheres.S → S2) (Θ : twoSpheres.S → E2 →L[ℝ] E2) (ψ : OpenPartialHomeomorph S2 E2)
  (y₀ : (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)) 0) (S : ℝ)

local notation "hA" => p1nb_isStdNeck C
local notation "hD" => p1nb_dense C
local notation "ηA" => p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
local notation "EA" => p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- The splicing core of the points `(a, η)` with the radii of `D`. -/
abbrev p1kxOO (C : NTChart sphTree2 ntCentre2) (D : P1hfDat) :=
  p1hfO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C)
    C.hδ0 isCutoff_stdCutoff D

/-- **The data on the sc-Banach space**: `F` is the coordinate change `(a, η) ↦ (a, η')`, `x₁` the
section of the glued centre, `U`, `U'` the families of fibre maps over `(a, η)` and `(a, η')`. -/
structure P1kxAmb (D : P1hfDat) (ε : ℝ) (f f' : E2 × E2 × ℝ → E2 →L[ℝ] E2) (e : ℝ) (he : 0 < e)
    (F : (parDom ℂ (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C))) 0 →
      (parDom ℂ (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C))) 0)
    (x₁ : (parDom ℂ (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C))) 0 →
      (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)) 0)
    (G G' : Set ((parDom ℂ (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C))) 0))
    (U U' : (parDom ℂ (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C))) 0 →
      (ntFib C) 0 →L[ℝ] (ntFib C) 0) : Prop where
  isOpen : IsOpen G
  isOpen' : IsOpen G'
  fib : P1BvFib (V := ℂ) (X := ntFib C) (Y := ntFib C) G U
  fib' : P1BvFib (V := ℂ) (X := ntFib C) (Y := ntFib C) G' U'
  mem : ∀ q ∈ p1kxOO C (D.cut he he), q ∈ G
  mem' : ∀ q ∈ p1kxOO C (D.cut he he), F q ∈ G'
  maps : ∀ q ∈ p1kxOO C (D.cut he he), F q ∈ p1kxOO C D
  fst : ∀ q ∈ p1kxOO C (D.cut he he), (F q).1 = q.1
  same : ∀ q ∈ p1kxOO C (D.cut he he), P1kjSameMap D.A stdCutoff L u Θ ψ q.1 (ηA q.2) (ηA (F q).2)
  zero : ηA y₀ (Sum.inl (pt 0)) = 0 → ∀ q ∈ p1kxOO C (D.cut he he),
    ηA q.2 (Sum.inl (pt 0)) = 0 → ηA (F q).2 (Sum.inl (pt 0)) = 0
  cen : ∀ q ∈ p1kxOO C (D.cut he he), P1kwCx C hA hD D.A ψ y₀ q.1 (x₁ q)
  gp : ∀ q ∈ p1kxOO C (D.cut he he), P1kwGp C hA hD X D.A ψ y₀ S ε q.1 (x₁ q) (F q).2
  lt : ∀ q ∈ p1kxOO C (D.cut he he), ‖q.1‖ < ntSpA1 C
  direct : ∀ q ∈ p1kxOO C (D.cut he he), ∀ (w : (ntFib C) 0) (ΩP ΩM : Form E2 sphere3),
    P1kwMem C hA hD X D.A ψ y₀ S q.1 (x₁ q) (F q).2 w ΩP ΩM →
    (q.1 ≠ 0 → ΩM = zwPull (t4kI q.1) ΩP) →
    ∃ F' : Form E2 twoSpheres, repC (F' : Form E2 sphTree2.X) (U q w).1 ∧
      p1bxWP q.1 (ηA (F q).2) F' = ΩP ∧ p1bxWM q.1 (ηA (F q).2) F' = ΩM
  reverse : ∀ q ∈ p1kxOO C (D.cut he he), ∀ (w : (ntFib C) 0) (F' : Form E2 twoSpheres)
    (ΩP ΩM : Form E2 sphere3),
    IsAntiOff jStd sphTree2.X ntCentre2.fold (F' : Form E2 sphTree2.X) →
    repC (F' : Form E2 sphTree2.X) w.1 → p1bxWP q.1 (ηA (F q).2) F' = ΩP →
    p1bxWM q.1 (ηA (F q).2) F' = ΩM → (q.1 ≠ 0 → ΩM = zwPull (t4kI q.1) ΩP) →
    (∀ z ∈ p1bxWp q.1, ΩP z ∈
      sphere3.antiLinearForms jStd (p1bucPm q.1 (p1bxPre (ηA (F q).2)) z) z) →
    (∀ z ∈ p1bxWm q.1, ΩM z ∈
      sphere3.antiLinearForms jStd (p1bucMm q.1 (p1bxPre (ηA (F q).2)) z) z) →
    P1kwMem C hA hD X D.A ψ y₀ S q.1 (x₁ q) (F q).2
      (p1b3Rho C (fun _ => q.1) 0 (U' (F q) w)) ΩP ΩM

variable {C X L u Θ ψ y₀ S}

/-- The same map, as the condition `P1kwCy`. -/
lemma p1kx_cy_of {T : P1hdTw twoSpheres} {a : ℂ} {η : Section E2 twoSpheres} {x : (EA) 0}
    (k : P1kjSameMap T stdCutoff L u Θ ψ a η (ηA x)) :
    P1kwCy C hA hD T ψ a (p1kjM L u Θ η) x :=
  ⟨fun a0 z => congrFun (k.1 a0) z, fun a0 y => congrFun (k.2 a0) y⟩

/-- **`W_{y₀}` is smooth.** -/
lemma p1kx_centre_smooth {T : P1hdTw twoSpheres} (hC : P1kjCen L u Θ ψ)
    (hu : ∀ z, p1Mob (T.c z) (p1kjW hA C.δ C.h0 C.hmono hD y₀ z) = u z) :
    ContMDiff 𝐈 𝐈 ∞ (p1bxPre (ηA y₀) : twoSpheres.S → S2) := by
  have hus : ContMDiff 𝐈 𝐈 ∞ u := fun z => by
    rcases z with y | y
    · exact (hC.u_main.sumElim hC.u_ghost).congr (fun z => by rcases z with z | z <;> rfl) _
    · exact (hC.u_main.sumElim hC.u_ghost).congr (fun z => by rcases z with z | z <;> rfl) _
  have e : (p1bxPre (ηA y₀) : twoSpheres.S → S2) = fun z => p1Mob (p1hdInv (T.c z)) (u z) :=
    funext fun z => by
      rw [← hu z, p1Mob_p1hdInv, p1MobInv_p1Mob]
  rw [e]
  intro z
  exact ContMDiffAt.comp (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
    (f := fun z => (p1hdInv (T.c z), u z)) z (contMDiff_p1Mob _)
    ((p1hdInv_smoothAt (T.smooth z)).prodMk (hus z))

set_option maxHeartbeats 1000000 in
-- the coordinate change of the bases and both families of fibre maps are combined
/-- **The coordinate change and the fibre maps exist near a nodal centre**, for every tree chart. -/
theorem p1kx_exists_amb (hs0 : ∀ o, C.A.s0 o = 1) (h1 : ∀ j, (ntA2 C).s0 j = 1) {κw Dw : ℝ}
    (hW : P1ndtWt C.δ κw Dw) (hC : P1kjCen L u Θ ψ) {D : P1hfDat}
    (hN : P1hkNeck hA C.δ C.h0 C.hmono hD D.r) (hR : P1kaRad hA C.δ C.h0 C.hmono hD D.r)
    (hyr : ‖y₀‖ < D.r) (hu : ∀ z, p1Mob (D.A.c z) (p1kjW hA C.δ C.h0 C.hmono hD y₀ z) = u z)
    {ε : ℝ} {f f' : E2 × E2 × ℝ → E2 →L[ℝ] E2} (H : P1kwSt C hA hD X D.A ψ y₀ S ε f f') :
    ∃ (e : ℝ) (he : 0 < e), e ≤ D.r ∧ ∃ F x₁ G G' U U',
      P1kxAmb C X L u Θ ψ y₀ S D ε f f' e he F x₁ G G' U U' := by
  obtain ⟨e₀, he₀, H₀⟩ := p1kj_two_amb hA C.δ C.h0 C.hmono hD (p1nb_glueCharts C)
    (p1nb_sigDisc C) h1 C.hδ0 C.hδ hW isCutoff_stdCutoff hC hN le_rfl hyr hu
  obtain ⟨V, V', F, G₀, hV, hF, -, -, hsub, hmap, -, -, -, hF0, hsame, hzero⟩ :=
    H₀ e₀ e₀ he₀ he₀ le_rfl le_rfl
  have h00 : ((0 : ℂ), (0 : (EA) 0)) ∈ V := hsub ⟨p1NO_axis hA C.δ C.h0 C.hmono hD
    (p1nb_glueCharts C) (p1nb_sigDisc C) C.hδ0 isCutoff_stdCutoff he₀
      (by rw [norm_zero]; exact saA1_pos _), by
        change ‖(0 : ℂ)‖ < e₀; rw [norm_zero]; exact he₀⟩
  have hys := p1kx_centre_smooth hC hu
  have eU : p1kwU C hA hD D.A y₀ = u := funext hu
  -- the map `s ↦ (s.1, 0)` and the points `x₁`
  set P₀ : (parDom ℂ (EA)) 0 → (parDom ℂ (EA)) 0 := fun s => (s.1, 0) with hP₀
  have hP₀s : ∀ {W : Set ((parDom ℂ (EA)) 0)}, IsOpen W →
      IsScSmooth (E := parDom ℂ (EA)) (F := parDom ℂ (EA)) W P₀ := fun hW =>
    IsScSmooth.scPair (p1nsi_isScDomain hW)
      ((ScBanach.prodFstOp (ScBanach.const ℂ) _).isScSmooth (p1nsi_isScDomain hW))
      (isScSmooth_const_of_mem_smooth (p1nsi_isScDomain hW) (Submodule.zero_mem _))
  have hP₀c : Continuous P₀ := continuous_fst.prodMk continuous_const
  have hVd := p1nsi_isScDomain (Y := parDom ℂ (EA)) hV
  set W₁ : Set ((parDom ℂ (EA)) 0) := P₀ ⁻¹' V with hW₁
  have hW₁o : IsOpen W₁ := hV.preimage hP₀c
  set x₁ : (parDom ℂ (EA)) 0 → (EA) 0 := fun s => (F (P₀ s)).2 with hx₁
  have hFsnd : IsScSmooth (E := parDom ℂ (EA)) (F := EA) V fun s => (F s).2 :=
    ((ScBanach.prodSndOp (ScBanach.const ℂ) _).isScSmooth
      (p1nsi_isScDomain (Y := parDom ℂ (EA)) isOpen_univ)).comp hVd
      (p1nsi_isScDomain (Y := parDom ℂ (EA)) isOpen_univ) hF (fun _ _ => mem_univ _)
  have hx₁s : ∀ {W : Set ((parDom ℂ (EA)) 0)}, IsOpen W → W ⊆ W₁ →
      IsScSmooth (E := parDom ℂ (EA)) (F := EA) W x₁ := fun hW hs =>
    IsScSmooth.comp (f := P₀) (g := fun s : (parDom ℂ (EA)) 0 => (F s).2)
      (p1nsi_isScDomain (Y := parDom ℂ (EA)) hW) hVd hFsnd (hP₀s hW) hs
  have hfst : ∀ {W : Set ((parDom ℂ (EA)) 0)}, IsOpen W →
      IsScSmooth (E := parDom ℂ (EA)) (F := ScBanach.const ℂ) W fun s => s.1 := fun hW =>
    (ScBanach.prodFstOp (ScBanach.const ℂ) _).isScSmooth (p1nsi_isScDomain hW)
  have hsnd : ∀ {W : Set ((parDom ℂ (EA)) 0)}, IsOpen W →
      IsScSmooth (E := parDom ℂ (EA)) (F := EA) W fun s => s.2 := fun hW =>
    (ScBanach.prodSndOp (ScBanach.const ℂ) _).isScSmooth (p1nsi_isScDomain hW)
  have hbase : ∀ y : (EA) 0, x₁ ((0 : ℂ), y) = y₀ := fun y => congrArg Prod.snd hF0
  -- the two families of fibre maps
  have o₁ : IsOpen (V ∩ W₁) := hV.inter hW₁o
  obtain ⟨Ga, Ua, Ua', a1, a2, a3, a4, -, a6⟩ := p1kw_maps hs0 (p1nb_glueCharts C) h1 H hys
    hN hR hyr o₁ (s₀ := ((0 : ℂ), (0 : (EA) 0))) ⟨h00, h00⟩ (hfst o₁) rfl
    (hx₁s o₁ inter_subset_right) (hFsnd.of_subset
      (p1nsi_isScDomain (Y := parDom ℂ (EA)) o₁) inter_subset_left) (hbase 0) (hbase 0)
  obtain ⟨Gb, Ub', Ub, b1, b2, b3, -, b5, b6⟩ := p1kw_maps hs0 (p1nb_glueCharts C) h1 H hys
    hN hR hyr hW₁o (s₀ := ((0 : ℂ), y₀)) h00 (hfst hW₁o) rfl
    (hx₁s hW₁o subset_rfl) (hsnd hW₁o) (hbase y₀) rfl
  -- the radius
  have hFc : ContinuousOn F V := hF.isSc1.isSc0.continuousOn_base
  have oB : IsOpen (Ga ∩ (V ∩ F ⁻¹' Gb)) := a1.inter (hFc.isOpen_inter_preimage hV b1)
  obtain ⟨e₁, he₁, hbox⟩ := p1kj_box hA C.δ C.h0 C.hmono hD oB
    ⟨a2, h00, by rw [mem_preimage, hF0]; exact b2⟩
  have hepos : 0 < min (min e₀ e₁) D.r := lt_min (lt_min he₀ he₁) D.pos
  have hl0 : min (min e₀ e₁) D.r ≤ e₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hl1 : min (min e₀ e₁) D.r ≤ e₁ := (min_le_left _ _).trans (min_le_right _ _)
  -- the points
  have hcut : ∀ q ∈ p1kxOO C (D.cut hepos hepos), q ∈ p1kxOO C (D.cut he₀ he₀) := by
    rintro q ⟨⟨k1, k2⟩, k3⟩
    exact ⟨⟨k1, lt_of_lt_of_le k2 hl0⟩, lt_of_lt_of_le k3 hl0⟩
  have hcut0 : ∀ q ∈ p1kxOO C (D.cut hepos hepos), ((q.1, 0) : (parDom ℂ (EA)) 0) ∈
      p1kxOO C (D.cut he₀ he₀) := fun q hq =>
    ⟨p1NO_axis hA C.δ C.h0 C.hmono hD (p1nb_glueCharts C) (p1nb_sigDisc C) C.hδ0
      isCutoff_stdCutoff he₀ ((mem_p1NO hA C.δ C.h0 C.hmono hD (p1nb_glueCharts C)
        (p1nb_sigDisc C) C.hδ0 isCutoff_stdCutoff).1 hq.1).1, (hcut q hq).2⟩
  have hin : ∀ q ∈ p1kxOO C (D.cut hepos hepos), q ∈ Ga ∩ (V ∩ F ⁻¹' Gb) := fun q hq =>
    hbox q (lt_of_lt_of_le hq.2 hl1) (lt_of_lt_of_le hq.1.2 hl1)
  -- `x₁` gives the glued centre
  have hx : ∀ q ∈ p1kxOO C (D.cut hepos hepos), P1kwCx C hA hD D.A ψ y₀ q.1 (x₁ q) := by
    intro q hq
    obtain ⟨-, m3⟩ := hsame _ (hcut0 q hq)
    have e0 : ηA (0 : (EA) 0) = 0 := p1NEta_zero ..
    have k := p1kx_cy_of m3
    rw [show ηA ((q.1, (0 : (EA) 0)) : (parDom ℂ (EA)) 0).2 = 0 from e0, p1kjM_zero, ← eU] at k
    exact k
  have hfe : ∀ q ∈ p1kxOO C (D.cut hepos hepos), x₁ (F q) = x₁ q := fun q hq => by
    change (F ((F q).1, 0)).2 = (F (q.1, 0)).2
    rw [(hsame _ (hcut q hq)).1]
  have ha := fun q hq => a6 q (hin q hq).1 (hx q hq)
  have hb : ∀ q (hq : q ∈ p1kxOO C (D.cut hepos hepos)), _ := fun q hq => by
    have k := b6 _ (hin q hq).2.2
    rw [hfe q hq, (hsame _ (hcut q hq)).1] at k
    exact k (hx q hq)
  exact ⟨_, hepos, min_le_right _ _, F, x₁, Ga, Gb, Ua, Ub,
    { isOpen := a1
      isOpen' := b1
      fib := a4
      fib' := b5
      mem := fun q hq => (hin q hq).1
      mem' := fun q hq => (hin q hq).2.2
      maps := fun q hq => (hmap _ (hcut q hq)).1
      fst := fun q hq => (hsame _ (hcut q hq)).1
      same := fun q hq => (hsame _ (hcut q hq)).2
      zero := fun h0 q hq => (hzero h0).1 q (hsub (hcut q hq))
      cen := hx
      gp := fun q hq => (ha q hq).1
      lt := fun q hq => (ha q hq).2.1
      direct := fun q hq => (ha q hq).2.2.1
      reverse := fun q hq => (hb q hq).2.2.2 }⟩

end Amb

end GWMemoir
