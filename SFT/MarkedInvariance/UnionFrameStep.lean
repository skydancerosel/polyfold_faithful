import SFT.MarkedInvariance.UnionSetupFrames
import SFT.MarkedInvariance.UnionFrameCross
import SFT.Invariance.UnionSignStep

/-!
# The sign rule in frames at the objects of a germ

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14, 15.2 and 18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (GAFA 2000), 1.8 and 1.9.

* `decoFrameSign_conjOp`: a morphism carries the sign of a frame of a kernel.
* `UnionSetup.HasFrameSignAt`: the sign rule in frames for the parts of the building over an object `g(u₀)` of the germ of a system of compatible charts, and for given decorations of the parts.
* **`IsFrameUnionSetup.exists_at`**: the rule at the centres of all systems of compatible charts gives the rule at `g(u₀)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle UnionSetup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {par : orbits H → ZMod 2} {bp : orbits H → Q} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

/-! ## 1. The sign along a morphism -/

section Sign

variable {o : DecoOrientation hF bp} {hsec : R.S.A.B.HasScPlusSectionsThrough}

theorem decoFrameSign_congr {x : R.S.A.X.PObj.Level 1} (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {T T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))} {d' : Deco bp (T'.bld (R.S.A.X.PObj.levelVal 1 x))} (h : o x T d hys = o x T' d' hys) (L : Op R x)
    {k : ℕ} (a : Fin k → R.S.A.X.PObj.tangentFiber x) : decoFrameSign o x T d L a = decoFrameSign o x T' d' L a := by
  rw [decoFrameSign_eq hys, decoFrameSign_eq hys, h]

/-- The change of the trivialization. -/
theorem IsLawful.decoFrameSign_unit (ho : IsLawful hsec par o) {x : R.S.A.X.PObj.Level 1} (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {T T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))} {d' : Deco bp (T'.bld (R.S.A.X.PObj.levelVal 1 x))}
    (h : Deco.Along (ChartTriv.morIso (T := T) (T' := T') (R.S.A.X.unit (R.S.A.X.PObj.levelVal 1 x)) (R.S.A.X.src_unit _) (R.S.A.X.tgt_unit _) T.mem T'.mem) d d') (L : Op R x) {k : ℕ} (a : Fin k → R.S.A.X.PObj.tangentFiber x) : decoFrameSign o x T' d' L a = decoFrameSign o x T d L a := by
  refine decoFrameSign_congr hys ?_ L a
  rw [← ho.act T T' _ (R.S.A.X.src_unit _) (R.S.A.X.tgt_unit _) d d' hys hys h]
  exact R.S.A.E.orMor_unit hF hsec rfl _ _ hys ▸ rfl

/-- Equivalent decorations give the same sign. -/
theorem IsLawful.decoFrameSign_eqv (ho : IsLawful hsec par o) {x : R.S.A.X.PObj.Level 1} (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {d d' : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))} (h : d.Eqv d') (L : Op R x)
    {k : ℕ} (a : Fin k → R.S.A.X.PObj.tangentFiber x) : decoFrameSign o x T d' L a = decoFrameSign o x T d L a := by
  refine ho.decoFrameSign_unit hys ?_ L a
  rw [ChartTriv.morIso_unit]
  exact Deco.Along.refl_iff.2 ⟨h.1, h.2.1, h.2.2⟩

/-- **The morphisms carry the sign of a frame.** -/
theorem decoFrameSign_conjOp (ho : IsLawful hsec par o) {x x' : R.S.A.X.PObj.Level 1} {T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x')} (φ : R.S.A.Mor) (hφ : φ ∈ R.S.A.X.PMor.levelSet 1)
    (hx : R.S.A.X.PObj.levelVal 1 x = R.S.A.X.src φ) (hy : R.S.A.X.PObj.levelVal 1 x' = R.S.A.X.tgt φ) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hys' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet) {d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))}
    {d' : Deco bp (T'.bld (R.S.A.X.PObj.levelVal 1 x'))} (h : Deco.Along (ChartTriv.morIso (T := T) (T' := T') φ hx.symm hy.symm T.mem T'.mem) d d') {L : Op R x} {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)} (hL : ∃ S ∈ p.linSet R.F, Polyfold.SBLocalization.Reads p L S) (h1 : Surjective L) {k : ℕ} (a : Fin k → R.S.A.X.PObj.tangentFiber x) :
    decoFrameSign o x' T' d' (conjOp φ hφ hx hy L) (fun i => R.S.A.X.tangentMorCLE hφ hx hy (a i)) = decoFrameSign o x T d L a := by
  have hc := linOr_conjOp hF hsec φ hφ hx hy hys hys' (o x T d hys) L
  rw [ho.act T T' φ hx.symm hy.symm d d' hys hys' h] at hc
  rw [decoFrameSign_eq hys, decoFrameSign_eq hys', hc]
  obtain ⟨S, hS, hr⟩ := hL
  have hfib : (linOr hF.2 hys (o x T d hys) L).carrier ⊆ Subtype.val '' (univ : Set (R.S.A.X.PObj.tangentFiber x)) := (linOr_dim_carrier hF.2 hys (o x T d hys) hS hr (hr.surjective h1)).2.trans_subset (image_mono (subset_univ _))
  have e : (fun i => (R.S.A.X.tangentMorCLE hφ hx hy (a i)).1) = R.S.A.X.tangentMor φ ∘ fun i => (a i).1 := funext fun i => R.S.A.X.tangentMorCLE_apply hφ hx hy (a i)
  rw [e]
  exact MPolyfold.frameSign_push (P := R.S.A.X.PObj) (injOn_tangentMor φ hφ hx hy) (fun v hv i => hfib (mem_fiber_of_mem_frames hF.2 hsec hys _ L rfl v hv i)) (a := fun i => (a i).1) fun i => ⟨a i, mem_univ _, rfl⟩

/-- **The sign of a frame at a part, carried along a morphism to another chart.** -/
theorem exists_part_frameSign (ho : IsLawful hsec par o)
    {y : R.S.A.Obj} {x x' : R.S.A.X.PObj.Level 1} (T : ChartTriv R y) (T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x')) (hV : R.S.A.X.PObj.levelVal 1 x ∈ T.V) (φ : R.S.A.Mor) (hφ : φ ∈ R.S.A.X.PMor.levelSet 1)
    (hx : R.S.A.X.PObj.levelVal 1 x = R.S.A.X.src φ) (hy : R.S.A.X.PObj.levelVal 1 x' = R.S.A.X.tgt φ) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hys' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet)
    {w : Building H 3 (δ.δ 0).δ} (i : Building.Iso w (T.bld (R.S.A.X.PObj.levelVal 1 x))) (f : Building.Iso w (T'.bld (R.S.A.X.PObj.levelVal 1 x'))) (d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) :
    ∃ θ : Building.Iso (T.bld (R.S.A.X.PObj.levelVal 1 x)) (T.bld (R.S.A.X.PObj.levelVal 1 x)), ∀ {L : Op R x} {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)}, (∃ S ∈ p.linSet R.F, Polyfold.SBLocalization.Reads p L S) → Surjective L → ∀ {k : ℕ} (a : Fin k → R.S.A.X.PObj.tangentFiber x),
      decoFrameSign o x' T' ((d.map i.symm).map f) (conjOp φ hφ hx hy L) (fun i => R.S.A.X.tangentMorCLE hφ hx hy (a i)) = decoFrameSign o x (T.move hV) (d.map θ) L a := by
  have k0 : Deco.Along (ChartTriv.morIso (T := T.move hV) (T' := T') φ hx.symm hy.symm (T.move hV).mem T'.mem) (d.map ((i.symm.trans f).trans (ChartTriv.morIso (T := T.move hV) (T' := T') φ hx.symm hy.symm (T.move hV).mem T'.mem).symm)) ((d.map i.symm).map f) :=
    Deco.along_cancel ((Deco.Along.map i.symm d).trans (Deco.Along.map f _))
  exact ⟨_, fun hL h1 _ a => decoFrameSign_conjOp ho (T := T.move hV) (T' := T') φ hφ hx hy hys hys' k0 hL h1 a⟩

/-- **The sign in another chart at the same object.** -/
theorem exists_unit_frameSign (ho : IsLawful hsec par o)
    {x : R.S.A.X.PObj.Level 1} (T T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (e : Deco bp (T'.bld (R.S.A.X.PObj.levelVal 1 x))) :
    ∃ e' : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x)), (e'.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = e.N.map (T'.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit ∧ e'.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = e.P.map (T'.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit) ∧
      ∀ (L : Op R x) {k : ℕ} (a : Fin k → R.S.A.X.PObj.tangentFiber x), decoFrameSign o x T e' L a = decoFrameSign o x T' e L a := by
  have h := Deco.Along.map (ChartTriv.morIso (T := T') (T' := T) (R.S.A.X.unit (R.S.A.X.PObj.levelVal 1 x)) (R.S.A.X.src_unit _) (R.S.A.X.tgt_unit _) T'.mem T.mem) e
  exact ⟨_, h.orbits, fun L _ a => ho.decoFrameSign_unit hys h L a⟩

end Sign

/-! ## 2. The sign at an object of the germ -/

set_option maxHeartbeats 2000000 in
-- the types of the operators in the charts are large
variable (par) in
/-- **The sign rule in frames at an object `x' = g(u₀)` of the germ of `F`**, for given decorations `d_k` of the parts: there are automorphisms `θ_k` of the parts and a decoration `e` of the building with the ends in the order `P₂ P₁`, `N₂ N₁` such that the rule holds for all operators which are related along `u ↦ g(u₀ + u)` and all frames of the kernels which are restrictions of each other. -/
def UnionSetup.HasFrameSignAt (o : DecoOrientation hF bp) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
    {x : R.S.A.X.PObj.Level 1} {F : UnionSetup R x (Fin 3)} {U : Set (F.X.Var 0)} (G : F.GermDom U)
    {u₀ : F.X.Var 0} (hu : u₀ ∈ U) (h₀ : u₀ ∈ F.X.Var.smooth) {x' : R.S.A.X.PObj.Level 1} (hx : R.S.A.X.PObj.levelVal 1 x' = (F.germ G).pt u₀) {xb' : Fin 3 → R.S.A.X.PObj.Level 1} (hxb : ∀ k, R.S.A.X.PObj.levelVal 1 (xb' k) = (F.germ G).ptb k u₀)
    (hV : R.S.A.X.PObj.levelVal 1 x' ∈ F.T.V) (hVb : ∀ k, R.S.A.X.PObj.levelVal 1 (xb' k) ∈ (F.Tb k).V) (hys : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ k, R.S.A.X.PObj.levelVal 1 (xb' k) ∈ R.S.A.X.PObj.smoothSet)
    (db : ∀ k, Deco bp ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (xb' k)))) : Prop :=
    ∃ (θ : ∀ k, Building.Iso ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (xb' k))) ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (xb' k)))) (e : Deco bp (F.T.bld (R.S.A.X.PObj.levelVal 1 x'))),
      e.N.map (F.T.bld (R.S.A.X.PObj.levelVal 1 x')).data.orbit = (db 1).N.map ((F.Tb 1).bld (R.S.A.X.PObj.levelVal 1 (xb' 1))).data.orbit ++ (db 0).N.map ((F.Tb 0).bld (R.S.A.X.PObj.levelVal 1 (xb' 0))).data.orbit ∧
      e.P.map (F.T.bld (R.S.A.X.PObj.levelVal 1 x')).data.orbit = (db 1).P.map ((F.Tb 1).bld (R.S.A.X.PObj.levelVal 1 (xb' 1))).data.orbit ++ (db 0).P.map ((F.Tb 0).bld (R.S.A.X.PObj.levelVal 1 (xb' 0))).data.orbit ∧
        ∀ (L : Op R x') (Lb : ∀ k, Op R (xb' k)), (UnionSetup.partShift G hu hx hxb ha hF.2.isScSmooth.1 h₀).toVarGerm.Related L Lb →
          (∃ S ∈ ((UnionSetup.partShift G hu hx hxb ha hF.2.isScSmooth.1 h₀).point hys).linSet R.F, Polyfold.SBLocalization.Reads ((UnionSetup.partShift G hu hx hxb ha hF.2.isScSmooth.1 h₀).point hys) L S) →
          (∀ k, ∃ S ∈ ((UnionSetup.partShift G hu hx hxb ha hF.2.isScSmooth.1 h₀).pointb hyb k).linSet R.F, Polyfold.SBLocalization.Reads ((UnionSetup.partShift G hu hx hxb ha hF.2.isScSmooth.1 h₀).pointb hyb k) (Lb k) S) →
          Surjective L → (∀ k, Surjective (Lb k)) →
          ∀ {m q p : ℕ} {a : Fin m → R.S.A.X.PObj.tangentFiber x'} {b : Fin q → R.S.A.X.PObj.tangentFiber x'} {c : Fin p → R.S.A.X.PObj.tangentFiber x'} {a' : ∀ k, Fin m → R.S.A.X.PObj.tangentFiber (xb' k)} {b₁ : Fin q → R.S.A.X.PObj.tangentFiber (xb' 1)} {c₀ : Fin p → R.S.A.X.PObj.tangentFiber (xb' 0)},
            UnionFrames (UnionSetup.partShift G hu hx hxb ha hF.2.isScSmooth.1 h₀).toVarGerm L Lb a b c a' b₁ c₀ →
            decoFrameSign o x' (F.T.move hV) e L (Fin.append (Fin.append a b) c) = faceSign (emptyMatching _ _) (db 0) (db 1) par * decoFrameSign o (xb' 0) ((F.Tb 0).move (hVb 0)) ((db 0).map (θ 0)) (Lb 0) (Fin.append (a' 0) c₀) *
              decoFrameSign o (xb' 1) ((F.Tb 1).move (hVb 1)) ((db 1).map (θ 1)) (Lb 1) (Fin.append (a' 1) b₁) * decoFrameSign o (xb' 2) ((F.Tb 2).move (hVb 2)) ((db 2).map (θ 2)) (Lb 2) (a' 2)

set_option maxHeartbeats 4000000 in
-- the types of the operators in the charts are large
/-- **The sign rule in frames at an object `x' = g(u₀)` of the germ of `F`.** There are automorphisms `θ_k` of the parts and a decoration `e` of the building with the ends in the order `P₂ P₁`, `N₂ N₁` such that the rule holds for all operators which are related along `u ↦ g(u₀ + u)`, and all frames. -/
theorem IsFrameUnionSetup.exists_at {Cls : Building H 3 (δ.δ 0).δ → Prop} {o : DecoOrientation hF bp} (h : IsFrameUnionSetup par Cls o) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
    {hsec : R.S.A.B.HasScPlusSectionsThrough} {par' : orbits H → ZMod 2} (ho : IsLawful hsec par' o) {x : R.S.A.X.PObj.Level 1} (F : UnionSetup R x (Fin 3)) {U : Set (F.X.Var 0)} (G : F.GermDom U) (hi : range (F.e 0) ∩ range (F.e 1) = range (F.e 2)) (hcov : range (F.e 0) ∪ range (F.e 1) = univ)
    {u₀ : F.X.Var 0} (hu : u₀ ∈ U) (h₀ : u₀ ∈ F.X.Var.smooth) (hO : F.X.var u₀ = F.X.center + F.X.ins 0 u₀) {x' : R.S.A.X.PObj.Level 1} (hx : R.S.A.X.PObj.levelVal 1 x' = (F.germ G).pt u₀) {xb' : Fin 3 → R.S.A.X.PObj.Level 1} (hxb : ∀ k, R.S.A.X.PObj.levelVal 1 (xb' k) = (F.germ G).ptb k u₀)
    (hV : R.S.A.X.PObj.levelVal 1 x' ∈ F.T.V) (hVb : ∀ k, R.S.A.X.PObj.levelVal 1 (xb' k) ∈ (F.Tb k).V) (hys : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ k, R.S.A.X.PObj.levelVal 1 (xb' k) ∈ R.S.A.X.PObj.smoothSet)
    (hCls : Cls (F.T.bld (R.S.A.X.PObj.levelVal 1 x'))) (hcyl : ∀ z, ¬ (F.T.bld (R.S.A.X.PObj.levelVal 1 x')).data.IsTrivialCyl z) (hN : ((F.Tb 2).bld (R.S.A.X.PObj.levelVal 1 (xb' 2))).data.neg = ∅) (hP : ((F.Tb 2).bld (R.S.A.X.PObj.levelVal 1 (xb' 2))).data.pos = ∅)
    (db : ∀ k, Deco bp ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (xb' k)))) :
    UnionSetup.HasFrameSignAt par o ha G hu h₀ hx hxb hV hVb hys hyb db := by
  -- the parts of the building over `x'`
  have hr := fun k => UnionSetup.restrictsToPart_at G k hu hx (hxb k)
  have hin := F.partSet_inter hi (R.S.A.X.PObj.levelVal 1 x')
  obtain ⟨p0, i0, -⟩ := hr 0
  obtain ⟨p1, i1, -⟩ := hr 1
  obtain ⟨pc, i2, -⟩ := (hr 2).congr_set hin.symm
  -- the system with the centre `x'`
  obtain ⟨F', g, hg, hW⟩ := F.exists_recentre hys hV hcyl fun k => (hr k).choose
  obtain ⟨U', G', -⟩ := F'.exists_germDom univ_mem
  have hyb' : ∀ k, R.S.A.X.PObj.levelVal 1 (F'.xb k) ∈ R.S.A.X.PObj.smoothSet := fun k => smooth_objb G' k
  obtain ⟨σ, hσ, h1, h2, h3, h4⟩ := F.exists_restr_recentre hF hsec ha hF.2.isScSmooth.1 G hu h₀ hO hx hxb F' G' hV hW hys hyb' hyb
  have hNc : (Building.part pc).data.neg = ∅ := eq_empty_of_forall_notMem fun z hz => notMem_empty _ (hN.subset ((i2.mem_neg z).2 hz))
  have hPc : (Building.part pc).data.pos = ∅ := eq_empty_of_forall_notMem fun z hz => notMem_empty _ (hP.subset ((i2.mem_pos z).2 hz))
  obtain ⟨f₁, f₂, fc, e, e1, e2, e3⟩ := h (α := F.T.bld (R.S.A.X.PObj.levelVal 1 x')) (F.bld_top _) hCls hcyl p0 p1 pc (F.partSet_union hcov _) hNc hPc ((db 0).map i0.symm) ((db 1).map i1.symm) ((db 2).map i2.symm) hys F' g (fun k => by
    refine (hg k).trans ?_
    fin_cases k
    · rfl
    · rfl
    · exact hin.symm) G'
  obtain ⟨θ₀, s0⟩ := exists_part_frameSign ho (F.Tb 0) (F'.Tb 0) (hVb 0) (σ 0) (hσ 0) (h1 0) (h2 0) (hyb 0) (hyb' 0) i0 f₁ (db 0)
  obtain ⟨θ₁, s1⟩ := exists_part_frameSign ho (F.Tb 1) (F'.Tb 1) (hVb 1) (σ 1) (hσ 1) (h1 1) (h2 1) (hyb 1) (hyb' 1) i1 f₂ (db 1)
  obtain ⟨θ₂, s2⟩ := exists_part_frameSign ho (F.Tb 2) (F'.Tb 2) (hVb 2) (σ 2) (hσ 2) (h1 2) (h2 2) (hyb 2) (hyb' 2) i2 fc (db 2)
  obtain ⟨e', ku, su⟩ := exists_unit_frameSign ho (F.T.move hV) F'.T hys e
  have o0 := (Deco.Along.map i0.symm (db 0)).orbits
  have o1 := (Deco.Along.map i1.symm (db 1)).orbits
  refine ⟨Fin.cons θ₀ (Fin.cons θ₁ (Fin.cons θ₂ finZeroElim)), e', ku.1.trans (e1.trans (congrArg₂ _ o1.1 o0.1)), ku.2.trans (e2.trans (congrArg₂ _ o1.2 o0.2)), fun L Lb hrel hL hLb a1 a2 m q p a b c a' b₁ c₀ hfr => ?_⟩
  obtain ⟨r1, r2, r3⟩ := h3 hrel hL hLb
  have main := e3 hys hyb' L _ r1 r2 r3 a1 (fun k => surjective_conjOp _ (hσ k) (h1 k) (h2 k) (a2 k)) (hfr.cross hσ h1 h2 h4)
  have sf := faceSign_empty_congr (par := par) (d := db 0) (d' := db 1) (e := (db 0).map i0.symm) (e' := (db 1).map i1.symm) o0.2 o1.1
  rw [← append_map (fun α => R.S.A.X.tangentMorCLE (hσ 0) (h1 0) (h2 0) α), ← append_map (fun α => R.S.A.X.tangentMorCLE (hσ 1) (h1 1) (h2 1) α), s0 (hLb 0) (a2 0), s1 (hLb 1) (a2 1), s2 (hLb 2) (a2 2), sf] at main
  exact (su L _).trans main

end SFT
