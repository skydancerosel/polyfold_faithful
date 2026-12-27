import SFT.Perturbation.PieceFormsSide

/-!
# The transport of forms from a chart to a uniformizing family

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 11.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, the proof of
Proposition 3.39; blueprint for the consistent perturbations, D1.7 (κ4).

Let `C : FamChange A X'` be the transition from a uniformizing family `A` of the domain of a building into a chart `X'`, with the map `f` of the parameters and the isomorphisms `Ψ_p : Ψ(p) → Ψ'(f(p))` over it.

* `isoMap`: an isomorphism of buildings as a `SideMap`.
* `FamChange.Pt`: the points `p` near the centre with an isomorphism over `f`; `FamChange.sideFam`: the family of the maps `Ψ_p`.
* **`FamChange.isSmoothAt`**: the hypotheses of `SideRules.lean` at the centre, for every cut-off `μ` which vanishes near the free punctures and is `1` near the nodal points in its support.
* **`FamChange.exists_formOp`**: the operators `B(p)` from the forms over `X'` to the forms over `A` with `B(p) η = μ · Ψ_p^* η`, sc-smooth in `p` for both filtrations.

The pieces of the surfaces need not be connected.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT.Perturbation

open SFT SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

attribute [local instance] marksFintype

/-! ## 1. Isomorphisms -/

/-- **An isomorphism `Ψ : Ψ_A(p) → Ψ_{A'}(p')`**, as a map between the glued surfaces, defined everywhere. -/
def isoMap {A A' : CenterFam δ} {p : A.Sp 0} {p' : A'.Sp 0} (h : A.Nice p) (h' : A'.Nice p') (Ψ : Building.Iso (A.glued p h.mem) (A'.glued p' h'.mem)) : SideMap (A'.side p' h') (A.side p h) where
  m := Ψ.φ.φ
  Ω := univ
  diff x _ := (Ψ.φ.φ.contMDiff x).mdifferentiableAt (by simp)
  inj x _ := Ψ.φ.D_injective x
  pts x _ := (Ψ.isoAlong (d := δ)).pts x |>.symm
  weight x _ hx k := ((Ψ.isoAlong (d := δ)).w k x hx).symm

/-- The maps are holomorphic. -/
theorem isoMap_holo {A A' : CenterFam δ} {p : A.Sp 0} {p' : A'.Sp 0} (h : A.Nice p) (h' : A'.Nice p') (Ψ : Building.Iso (A.glued p h.mem) (A'.glued p' h'.mem)) (x : (A.glued p h.mem).dom.S) (v : E2) :
    tm (A.glued p h.mem).dom (A'.glued p' h'.mem).dom (isoMap h h' Ψ).m x ((A.glued p h.mem).dom.j.J x v) = (A'.glued p' h'.mem).dom.j.J (Ψ.φ.φ x) (tm (A.glued p h.mem).dom (A'.glued p' h'.mem).dom (isoMap h h' Ψ).m x v) :=
  congrArg (fun T : E2 →L[ℝ] E2 => T v) (Ψ.φ.holo x)

theorem isoMap_rel {A A' : CenterFam δ} {p : A.Sp 0} {p' : A'.Sp 0} {h : A.Nice p} {h' : A'.Nice p'} {Ψ : Building.Iso (A.glued p h.mem) (A'.glued p' h'.mem)} {y : A'.Srf.S} {y' : A.Srf.S} :
    (isoMap h h' Ψ).Rel y y' ↔ Ψ.φ.φ (A.pr p y') = A'.pr p' y := ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-! ## 2. The family of the maps `Ψ_p` -/

variable {A : CenterFam δ} {X' : ChartData δ}

namespace FamChange

variable {p₀' : X'.Sp 0} {hp' : p₀' ∈ X'.O} {Φ₀ : Building.Iso (A.glued A.center A.center_mem) (X'.glued p₀' hp')} (C : FamChange A X' hp' Φ₀)

/-- **The points `p` with an isomorphism `Ψ_p` over `f`.** -/
structure Pt where
  p : A.Sp 0
  nice : A.Nice p
  memU : p ∈ C.M.U
  memO : p ∈ C.O
  hq : C.f p ∈ X'.O
  nice' : X'.toFam.Nice (C.f p)
  Ψ : Building.Iso (A.glued p nice.mem) (X'.glued (C.f p) hq)
  isOver : C.Over nice.mem hq Ψ

instance : TopologicalSpace C.Pt := TopologicalSpace.induced Pt.p inferInstance

theorem continuous_p : Continuous (Pt.p : C.Pt → A.Sp 0) := continuous_induced_dom

theorem eventually_pt {q : A.Sp 0 → Prop} {t₀ : C.Pt} (h : ∀ᶠ p in 𝓝 t₀.p, q p) : ∀ᶠ t in 𝓝 t₀, q t.p := (C.continuous_p.tendsto t₀).eventually h

/-- There is such a point over the centre. -/
theorem exists_pt (D' : X'.FormData) : ∃ t : C.Pt, t.p = A.center := by
  obtain ⟨h1, h2, hq, Ψ, h3⟩ := C.eventually_iso.self_of_nhds A.center_mem
  exact ⟨⟨_, (CenterFam.eventually_nice A).self_of_nhds A.center_mem, h2, h1, hq, CenterFam.nice_toFam D' hq, Ψ, h3⟩, rfl⟩

/-- **The family of the maps `Ψ_p`**, from the surfaces of `A` to those of `X'`. -/
def sideFam : SideFam X'.toFam.Nk A.Nk C.Pt (∀ c, C.D.WSp c) X'.𝓕.DefPar A.𝓕.DefPar where
  𝔊 t := X'.toFam.side (C.f t.p) t.nice'
  𝔊' t := A.side t.p t.nice
  𝔪 t := isoMap t.nice t.nice' t.Ψ
  θ t := C.M.theta t.p
  v t := (C.f t.p).2
  v' t := t.p.2
  𝔨 := X'.𝓕.strF
  𝔨' := A.𝓕.strF
  hκ t := CenterFam.str_eq (A := X'.toFam) t.nice'.par
  hκ' t := CenterFam.str_eq t.nice.par

/-- The parameters `((θ(p), a'(p)), (a(p), (v'(p), v(p))))`. -/
def opPars (p : A.Sp 0) : SidePar X'.toFam.Srf.nodes A.Srf.nodes (∀ c, C.D.WSp c) X'.𝓕.DefPar A.𝓕.DefPar := ((C.M.theta p, hatPar (C.f p).1), (hatPar p.1, ((C.f p).2, p.2)))

theorem pars_eq (t : C.Pt) : C.sideFam.pars t = C.opPars t.p := rfl

variable {C}

theorem Pt.rel_iff {t : C.Pt} {y : X'.Srf.S} {y' : A.Srf.S} (h : C.Rel t.p y' y) : (C.sideFam.𝔪 t).Rel y y' := isoMap_rel.2 (h t.nice.mem t.hq t.Ψ t.isOver)

/-- The gluing constants of the member `f(p)` of `X'`. -/
theorem Pt.plumb_eq (t : C.Pt) (c : A.I) : X'.𝓕.T.plumb (X'.𝓕.parO (C.f t.p)) (C.D.e c) = (X'.𝓕.T.F (C.D.e c)).c .exponential ((C.D.g c).μ (C.tauAt t.p c)) := by
  have h1 := C.tr.par_eq t.p t.memO t.nice.mem.1
  change (X'.𝓕.T.F (C.D.e c)).c .exponential (X'.𝓕.parO (C.f t.p) (C.D.e c)) = _
  rw [h1, C.M.par_apply]

variable (C)

/-- **The parameters are sc-smooth** near the centre. -/
theorem exists_isScSmooth_opPars : ∃ N : Set (A.Sp 0), IsOpen N ∧ A.center ∈ N ∧ IsRelOpenInQuadrant A.Sp {p | ∀ m, 0 ≤ p.1.1 m} (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) ∧
    IsScSmooth (E := A.Sp) (F := ScBanach.const (SidePar X'.toFam.Srf.nodes A.Srf.nodes (∀ c, C.D.WSp c) X'.𝓕.DefPar A.𝓕.DefPar)) (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) C.opPars := by
  have q1 : IsRelOpenInQuadrant A.Sp {p | ∀ m, 0 ≤ p.1.1 m} ((C.O ∩ C.M.U ∩ (fun p : A.Sp 0 => p.1) ⁻¹' glueOpen A.hB) ∩ {p | ∀ m, 0 ≤ p.1.1 m}) :=
    ⟨isPartialQuadrant_PSp A.𝓕, _, (C.tr.isOpen.inter C.M.isOpen_U).inter ((isOpen_glueOpen A.hB).preimage continuous_fst), rfl⟩
  have s1 : IsScSmooth (E := A.Sp) (F := X'.Sp) ((C.O ∩ C.M.U ∩ (fun p : A.Sp 0 => p.1) ⁻¹' glueOpen A.hB) ∩ {p | ∀ m, 0 ≤ p.1.1 m}) C.f := IsScSmooth.of_subset q1.isScDomain (show _ ⊆ C.O ∩ {p : A.Sp 0 | ∀ m, 0 ≤ p.1.1 m} from fun p hp => ⟨hp.1.1.1, hp.2⟩) C.tr.smooth
  have q2 := q1.inter_preimage (continuousOn_of_isScSmooth s1) ((isOpen_glueOpen X'.hB).preimage continuous_fst)
  obtain ⟨O, o1, o2⟩ := q2.relOpen
  have hc : A.center ∈ O := by
    have h1 : A.center ∈ O ∩ {p : A.Sp 0 | ∀ m, 0 ≤ p.1.1 m} := by
      rw [← o2]
      refine ⟨⟨⟨⟨C.tr.mem, C.M.mem_U⟩, A.center_dom.1⟩, A.center_mem.1⟩, ?_⟩
      change (C.f A.center).1 ∈ glueOpen X'.hB
      rw [C.f_center]; exact (hatDom_subset X'.hB (ChartData.mem_hatDom hp')).1
    exact h1.1
  refine ⟨O, o1, hc, ⟨isPartialQuadrant_PSp A.𝓕, O, o1, rfl⟩, ?_⟩
  rw [← o2]
  have hU := q2.isScDomain
  have s2 := IsScSmooth.of_subset hU inter_subset_left s1
  have a1 : IsScSmooth (E := A.Sp) (F := ScBanach.const (A.Srf.nodes → ℂ)) _ fun p => hatPar p.1 :=
    IsScSmooth.comp hU (isScDomain_open (isOpen_glueOpen A.hB)) isScSmooth_hatPar ((ScBanach.prodFstOp _ _).isScSmooth hU) fun p hp => hp.1.1.2
  have a2 := ChartData.isScSmooth_hatPar_of hU s2 fun p hp => hp.2
  have a3 : IsScSmooth (E := A.Sp) (F := ScBanach.const A.𝓕.DefPar) _ fun p => p.2 := (ScBanach.prodSndOp _ _).isScSmooth hU
  have a4 : IsScSmooth (E := A.Sp) (F := ScBanach.const X'.𝓕.DefPar) _ fun p => (C.f p).2 := IsScSmooth.comp hU (isScDomain_univ _) ((ScBanach.prodSndOp _ _).isScSmooth (isScDomain_univ _)) s2 (mapsTo_univ _ _)
  have a5 : IsScSmooth (E := A.Sp) (F := ScBanach.const (∀ c, C.D.WSp c)) _ C.M.theta := IsScSmooth.of_subset hU (fun p hp => hp.1.1.1.2) C.M.isScSmooth_theta
  exact isScSmooth_constPair hU (isScSmooth_constPair hU a5 a2) (isScSmooth_constPair hU a1 (isScSmooth_constPair hU a4 a3))

theorem continuousAt_pars {t₀ : C.Pt} (h₀ : t₀.p = A.center) : ContinuousAt C.sideFam.pars t₀ := by
  obtain ⟨N, n1, n2, -, n4⟩ := C.exists_isScSmooth_opPars
  have h1 := (continuousOn_of_isScSmooth n4) A.center ⟨n2, A.center_mem.1⟩
  have h2 : Tendsto (Pt.p : C.Pt → A.Sp 0) (𝓝 t₀) (𝓝[N ∩ {p | ∀ m, 0 ≤ p.1.1 m}] A.center) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h₀ ▸ C.continuous_p.tendsto t₀, ?_⟩
    filter_upwards [C.eventually_pt (q := fun p => p ∈ N) (n1.mem_nhds (h₀ ▸ n2))] with t ht using ⟨ht, t.nice.mem.1⟩
  have h3 : Tendsto (fun t : C.Pt => C.opPars t.p) (𝓝 t₀) (𝓝 (C.opPars A.center)) := h1.tendsto.comp h2
  have h4 : C.sideFam.pars t₀ = C.opPars A.center := congrArg C.opPars h₀
  rw [ContinuousAt, h4]
  exact h3

/-! ## 3. The hypotheses at the centre -/

/-- **The family of the `Ψ_p` satisfies the hypotheses at the centre.** -/
theorem isSmoothAt (D' : X'.FormData) {t₀ : C.Pt} (h₀ : t₀.p = A.center) {μ : A.Srf.S → ℝ} (hμ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ μ) (hfree : ∀ y ∈ tsupport μ, y ∉ A.B.neg ∪ A.B.pos)
    (hnode : ∀ y ∈ tsupport μ, y ∈ A.Srf.nodalPts → ∀ᶠ z in 𝓝 y, μ z = 1) : C.sideFam.IsSmoothAt μ t₀ where
  cont := C.continuousAt_pars h₀
  smooth := by
    have e : C.sideFam.v t₀ = p₀'.2 := by change (C.f t₀.p).2 = p₀'.2; rw [h₀, C.f_center]
    rw [e]; exact (ChartData.eventually_strJ D' hp').mono fun _ h => h.1
  smooth' := by
    have e : C.sideFam.v' t₀ = 0 := by change t₀.p.2 = 0; rw [h₀]; rfl
    rw [e]; exact A.𝓕.eventually_strF
  cutoff := hμ
  supp y hy hs := by
    refine CenterFam.exists_neck_eq A ?_
    rcases (mem_pts_iff A.hB).1 hy with ((h | ⟨z, h⟩) | (h | ⟨z, h⟩)) | h
    · exact absurd (Or.inr h) (hfree y hs)
    · exact ⟨_, h.1, Sym2.mem_mk_left _ _⟩
    · exact absurd (Or.inl h) (hfree y hs)
    · exact ⟨_, h.1, Sym2.mem_mk_right _ _⟩
    · exact h
  core := by
    rintro ⟨c, y₀⟩ hs hd hw
    have hU := t₀.memU
    have h1 : y₀ ∈ (A.𝓕.S.G c).𝒟.dom (A.𝓕.T.plumb (A.𝓕.parO t₀.p) c) := (CenterFam.mem_dom_piece t₀.nice).1 hd
    have h2 : y₀ ∉ nodalPts (A.Y c) := fun h => hw ((mem_pts_iff A.hB).2 (Or.inr (mem_nodalPts_sigma.2 h)))
    obtain ⟨F, f1, f2, f3⟩ := C.exists_rep hU c h1 h2
    have f1' : ∀ᶠ q in 𝓝 (C.M.theta t₀.p, y₀), ContMDiffAt (𝓘(ℝ, ∀ c, C.D.WSp c).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (fun q : (∀ c, C.D.WSp c) × (A.Y c).S => F (q.1 c, q.2)) q := by
      have t1 : Tendsto (fun q : (∀ c, C.D.WSp c) × (A.Y c).S => (q.1 c, q.2)) (𝓝 (C.M.theta t₀.p, y₀)) (𝓝 (C.M.theta t₀.p c, y₀)) := (((continuous_apply c).comp continuous_fst).prodMk continuous_snd).tendsto _
      filter_upwards [t1.eventually f1] with q hq
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, C.D.WSp c).prod 𝓘(ℝ, E2)) (g := F) (f := fun q : (∀ c, C.D.WSp c) × (A.Y c).S => (q.1 c, q.2)) q hq
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun c => C.D.WSp c) c).contMDiff.comp contMDiff_fst).contMDiffAt.prodMk contMDiffAt_snd)
    obtain ⟨G, a1, a2⟩ := exists_pieceComp (Y := X'.Y) (Y' := A.Y) (c := C.D.e c) (c' := c) (A := ℝ) (a₀ := 0) (ρ := fun q : ℝ × X'.Srf.S => q.2) f1' (Eventually.of_forall fun _ => contMDiffAt_snd)
    refine ⟨fun q => G ((q.1, 0), q.2), ?_, (eventually_piece (Y := A.Y)).2 ?_⟩
    · have t1 : Tendsto (fun q : (∀ c, C.D.WSp c) × A.Srf.S => (((q.1, (0 : ℝ)), q.2) : ((∀ c, C.D.WSp c) × ℝ) × A.Srf.S)) (𝓝 (C.M.theta t₀.p, inPiece A.Y c y₀)) (𝓝 ((C.M.theta t₀.p, 0), inPiece A.Y c y₀)) :=
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd).tendsto (C.M.theta t₀.p, inPiece A.Y c y₀)
      filter_upwards [t1.eventually a1] with q hq
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, (∀ c, C.D.WSp c) × ℝ).prod 𝓘(ℝ, E2)) (g := G) (f := fun q : (∀ c, C.D.WSp c) × A.Srf.S => (((q.1, (0 : ℝ)), q.2) : ((∀ c, C.D.WSp c) × ℝ) × A.Srf.S)) q hq
        (((contDiff_id.prodMk contDiff_const).contMDiff.comp contMDiff_fst).contMDiffAt.prodMk contMDiffAt_snd)
    · have t1 : Tendsto (fun z : C.Pt × (A.Y c).S => (z.1.p, z.2)) (𝓝 (t₀, y₀)) (𝓝 (t₀.p, y₀)) := ((C.continuous_p.comp continuous_fst).prodMk continuous_snd).tendsto (t₀, y₀)
      filter_upwards [t1.eventually f3] with z hz
      have e1 : G ((C.M.theta z.1.p, 0), inPiece A.Y c z.2) = inPiece X'.Y (C.D.e c) (F (C.M.theta z.1.p c, z.2)) := a2 _ _ _
      change G ((C.M.theta z.1.p, 0), inPiece A.Y c z.2) ∈ _ ∧ (C.sideFam.𝔪 z.1).Rel (G ((C.M.theta z.1.p, 0), inPiece A.Y c z.2)) (inPiece A.Y c z.2)
      rw [e1]
      refine ⟨(CenterFam.mem_dom_piece (A := X'.toFam) z.1.nice').2 ?_, Pt.rel_iff hz.2⟩
      have h3 := hz.1
      rw [← Pt.plumb_eq] at h3
      exact h3
  node q' hs hq := by
    refine ⟨hnode _ hs (nodePt_nodal A.hB q'), ?_⟩
    obtain ⟨c, x, hx⟩ : ∃ c, ∃ x : nodalPts (A.Y c), A.Nk.pt q' = ⟨c, x.1⟩ := ⟨_, ⟨_, mem_nodalPts_sigma.1 (nodePt_nodal A.hB q')⟩, rfl⟩
    obtain ⟨n1, n2⟩ := CenterFam.neck_piece q' x hx
    have h0 : (A.𝓕.T.plumb (A.𝓕.parO t₀.p) c).at' x = 0 := by rw [n2 _ t₀.nice]; exact gluingConst_eq_zero_iff.2 hq
    obtain ⟨y, a, b, u, ρ, r1, r2, h1, h2, h3, h4, h5⟩ := C.exists_neck t₀.memU c x h0
    obtain ⟨q, hqy⟩ := CenterFam.exists_neck_eq X'.toFam (y := ⟨C.D.e c, y.1⟩) (mem_nodalPts_sigma.2 y.2)
    obtain ⟨m1, m2⟩ := CenterFam.neck_piece (A := X'.toFam) q y hqy
    have pc : Tendsto (fun w : ∀ c, C.D.WSp c => w c) (𝓝 (C.M.theta t₀.p)) (𝓝 (C.M.theta t₀.p c)) := (continuous_apply c).tendsto _
    have dc : ∀ w, ContDiffAt ℝ ∞ (fun w : ∀ c, C.D.WSp c => w c) w := fun w => (ContinuousLinearMap.proj (R := ℝ) (φ := fun c => C.D.WSp c) c).contDiff.contDiffAt
    -- the normal form, for the points `t`
    have key : ∀ᶠ t : C.Pt in 𝓝 t₀, gluingConst (hatPar (C.f t.p).1 q.1) = gluingConst (hatPar t.p.1 q'.1) * Complex.exp (b (C.M.theta t.p c)) ∧
        ∀ z : ℂ, ‖z‖ < ρ → (gluingConst (hatPar t.p.1 q'.1) ≠ 0 → ‖gluingConst (hatPar t.p.1 q'.1)‖ / ρ < ‖z‖) →
          (C.sideFam.𝔪 t).Rel ((X'.toFam.Nk.φ q).symm (neckFactor a u (C.M.theta t.p c) (gluingConst (hatPar t.p.1 q'.1)) z)) ((A.Nk.φ q').symm z) := by
      filter_upwards [C.eventually_pt h5] with t ht
      rw [← Pt.plumb_eq, n2 _ t.nice] at ht
      refine ⟨(m2 _ t.nice').symm.trans ht.1, fun z hz hz' => ?_⟩
      rw [m1, n1]
      exact Pt.rel_iff (ht.2 z hz hz').2
    have k0 := key.self_of_nhds
    have c0 : gluingConst (hatPar t₀.p.1 q'.1) = 0 := gluingConst_eq_zero_iff.2 hq
    refine ⟨q, fun w => a (w c), fun w => b (w c), fun z => u (z.1 c, z.2), ρ, r1, r2, ?_, ?_, ?_, fun w => h4 _, ?_, ?_, key⟩
    · filter_upwards [pc.eventually h1] with w hw using ContDiffAt.comp (g := a) w hw (dc w)
    · filter_upwards [pc.eventually h2] with w hw using ContDiffAt.comp (g := b) w hw (dc w)
    · have t2 : Tendsto (fun z : (∀ c, C.D.WSp c) × (ℂ × ℂ) => (z.1 c, z.2)) (𝓝 (C.M.theta t₀.p, 0)) (𝓝 (C.M.theta t₀.p c, 0)) := (((continuous_apply c).comp continuous_fst).prodMk continuous_snd).tendsto (C.M.theta t₀.p, (0 : ℂ × ℂ))
      filter_upwards [t2.eventually h3] with z hz
      exact ContDiffAt.comp (g := u) (f := fun z : (∀ c, C.D.WSp c) × (ℂ × ℂ) => (z.1 c, z.2)) z hz (((dc z.1).comp z contDiffAt_fst).prodMk contDiffAt_snd)
    · refine gluingConst_eq_zero_iff.1 (k0.1.trans ?_)
      rw [c0, zero_mul]
    · have k1 := k0.2 0 (by rw [norm_zero]; exact r1) fun h => absurd c0 h
      have e1 : ∀ w c, neckFactor a u w c 0 = 0 := fun w c => zero_mul _
      have p0 : ∀ {S : NodedSurface} {W : EndSystem S} {I : Type} (N : W.Necks I) (q : I × Bool), N.pt q = (N.φ q).symm 0 := fun N q => by
        have h := (N.disk q).hol
        rw [← h.2.1, (N.φ q).left_inv h.1]
      rw [e1, ← p0, ← p0] at k1
      exact k1

/-! ## 4. The operators -/

/-- **The transport of forms from the chart `X'` to the family `A`**: there are operators `B(p)`, sc-smooth in `p` for both filtrations near the centre, on `{r ≥ 0}`, such that for every isomorphism `Ψ_p` over `f` the form `B(p) η` is `μ · Ψ_p^* η`, at the points with `s < R/2 + 1`. -/
theorem exists_formOp (D' : X'.FormData) {μ : A.Srf.S → ℝ} (hμ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ μ) (hfree : ∀ y ∈ tsupport μ, y ∉ A.B.neg ∪ A.B.pos)
    (hnode : ∀ y ∈ tsupport μ, y ∈ A.Srf.nodalPts → ∀ᶠ z in 𝓝 y, μ z = 1) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) :
    ∃ (N : Set (A.Sp 0)) (B : A.Sp 0 → (X'.toFam.Wt.cform hJ 2 le_rfl) 0 →L[ℝ] (A.Wt.cform hJ 2 le_rfl) 0), IsOpen N ∧ A.center ∈ N ∧
      ScFibMap (E := A.Sp) (F := X'.toFam.Wt.cform hJ 2 le_rfl) (F' := A.Wt.cform hJ 2 le_rfl) (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) B ∧
      ∀ t : C.Pt, t.p ∈ N → ∀ v η', (C.sideFam.𝔪 t).Transported J₀ μ (evLin hJ X'.toFam.Wt 2 le_rfl 0 v) η' → ∀ y ∈ A.Nk.mid (hatPar t.p.1), evLin hJ A.Wt 2 le_rfl 0 (B t.p v) y = η' y := by
  obtain ⟨t₀, h₀⟩ := C.exists_pt D'
  obtain ⟨O, B, b1, b2, b3, b4⟩ := (C.isSmoothAt D' h₀ hμ hfree hnode).exists_operator hJ A.hβ
  obtain ⟨N₁, n1, n2, n3, n4⟩ := C.exists_isScSmooth_opPars
  -- the neighbourhood
  obtain ⟨u, u1, u2⟩ := (mem_nhds_induced (Pt.p : C.Pt → A.Sp 0) t₀ _).1 b4
  rw [h₀] at u1
  obtain ⟨V, v1, v2, v3⟩ := _root_.mem_nhds_iff.1 u1
  have q1 := n3.inter_preimage (continuousOn_of_isScSmooth n4) b1
  obtain ⟨O', o1, o2⟩ := q1.relOpen
  have hc : A.center ∈ O' := by
    have h1 : A.center ∈ O' ∩ {p : A.Sp 0 | ∀ m, 0 ≤ p.1.1 m} := by
      rw [← o2]
      refine ⟨⟨n2, A.center_mem.1⟩, ?_⟩
      have h2 : C.opPars A.center = C.sideFam.pars t₀ := (congrArg C.opPars h₀).symm
      rw [mem_preimage, h2]; exact b2
    exact h1.1
  have q2 : IsRelOpenInQuadrant A.Sp {p | ∀ m, 0 ≤ p.1.1 m} (O' ∩ V ∩ {p | ∀ m, 0 ≤ p.1.1 m}) := ⟨isPartialQuadrant_PSp A.𝓕, _, o1.inter v2, rfl⟩
  have e1 : ∀ p ∈ O' ∩ V ∩ {p : A.Sp 0 | ∀ m, 0 ≤ p.1.1 m}, p ∈ N₁ ∩ {p : A.Sp 0 | ∀ m, 0 ≤ p.1.1 m} ∧ C.opPars p ∈ O := fun p hp => by
    have h1 : p ∈ O' ∩ {p : A.Sp 0 | ∀ m, 0 ≤ p.1.1 m} := ⟨hp.1.1, hp.2⟩
    rw [← o2] at h1; exact h1
  refine ⟨O' ∩ V, fun p => B (C.opPars p), o1.inter v2, ⟨hc, v3⟩, ?_, fun t ht v η' h y hy => u2 (v1 ht.2) v η' h y hy⟩
  exact ScFibMap.comp q2 (relOpen_const b1) (IsScSmooth.of_subset q2.isScDomain (fun p hp => (e1 p hp).1) n4) (fun p hp => (e1 p hp).2) b3 (ScFibMap.const q2 (ScOperator.id _))

end FamChange

end SFT.Perturbation
