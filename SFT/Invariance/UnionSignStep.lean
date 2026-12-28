import SFT.Invariance.UnionCompare
import SFT.Invariance.UnionDecoSign
import SFT.Invariance.UnionAtSetup

/-!
# The sign of a union at an object near the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 15.2; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (GAFA 2000), Sections 1.8 and 1.9.

* **`IsBlockUnionSetup.exists_at`**: `F` is a system of compatible charts at `x` with the germ `g`, and `x' = g(u₀)`. The sign formula for the systems which are centred at `x'` gives the sign formula for the operators over `x'` which are related along `u ↦ g(u₀ + u)`. The decorations of the parts are given up to automorphisms, which do not depend on the operators.
* `exists_part_sign`, `exists_unit_sign`: the sign of an operator which is carried along a morphism to another chart.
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

universe u

/-! ## 1. The operators along a morphism -/

section Mor

variable {A : SEP.{u}} {x y : A.X.PObj.Level 1} (φ : A.Mor) (hφ : φ ∈ A.X.PMor.levelSet 1) (hx : A.X.PObj.levelVal 1 x = A.X.src φ) (hy : A.X.PObj.levelVal 1 y = A.X.tgt φ) {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}}

theorem muLin_injective : Injective (muLin φ hx.symm hy.symm) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have h1 := muLin_comp (A := A) (A.X.inv φ) φ hx.symm hy.symm ((A.X.src_inv φ).trans hy.symm) ((A.X.tgt_inv φ).trans hx.symm)
  have h2 : ∀ (ψ : A.Mor) (u : A.Obj) (hs : A.X.src ψ = u) (ht : A.X.tgt ψ = u), ψ = A.X.unit u → muLin ψ hs ht = LinearMap.id := by
    rintro _ u hs ht rfl
    exact muLin_unit u
  have h3 := h2 _ _ ((A.X.src_comp _ φ ((A.X.src_inv φ).trans rfl)).trans hx.symm) ((A.X.tgt_comp _ φ ((A.X.src_inv φ).trans rfl)).trans ((A.X.tgt_inv φ).trans hx.symm)) ((A.X.inv_comp φ).trans (congrArg A.X.unit hx.symm))
  have h4 := DFunLike.congr_fun (h1.symm.trans h3) w
  exact h4.symm.trans ((congrArg (muLin (A.X.inv φ) ((A.X.src_inv φ).trans hy.symm) ((A.X.tgt_inv φ).trans hx.symm)) hw).trans (map_zero _))

theorem surjective_conjOp (h : Surjective L) : Surjective (conjOp φ hφ hx hy L) :=
  (muLin_surjective φ hx.symm hy.symm).comp (h.comp (A.X.tangentMorCLE hφ hx hy).symm.surjective)

theorem finrank_ker_conjOp : finrank ℝ (LinearMap.ker (conjOp φ hφ hx hy L)) = finrank ℝ (LinearMap.ker L) := by
  let t := (A.X.tangentMorCLE hφ hx hy).symm.toLinearEquiv
  refine (t.ofSubmodules (LinearMap.ker (conjOp φ hφ hx hy L)) (LinearMap.ker L) ?_).finrank_eq
  ext v
  have key : ∀ w, conjOp φ hφ hx hy L w = 0 ↔ L (t w) = 0 := fun w => ⟨fun h => muLin_injective φ hx hy (h.trans (map_zero _).symm), fun h => (congrArg (muLin φ hx.symm hy.symm) h).trans (map_zero _)⟩
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (key w).1 hw
  · intro hv
    exact ⟨t.symm v, (key _).2 ((congrArg L (t.apply_symm_apply v)).trans hv), t.apply_symm_apply v⟩

end Mor

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {par : orbits H → ZMod 2} {bp : orbits H → Q} {m : ℕ}

theorem Building.Deco.along_cancel {α β : Building H 3 (δ.δ 0).δ} {t f : Building.Iso α β} {d : Deco bp α} {d' : Deco bp β} (h : Deco.Along t d d') : Deco.Along f (d.map (t.trans f.symm)) d' := by
  have h1 := (Deco.Along.map (t.trans f.symm) d).symm.trans h
  have h2 : (t.trans f.symm).symm.trans t = f := Building.Iso.ext (NodedSurface.Iso.ext fun ζ => t.φ.φ.apply_symm_apply (f.φ.φ ζ))
  rwa [h2] at h1

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

/-- The centres of the parts are smooth. -/
theorem UnionSetup.smooth_objb {x : R.S.A.X.PObj.Level 1} {𝒦 : Type} {F : UnionSetup R x 𝒦} {U : Set (F.X.Var 0)} (G : F.GermDom U) (k : 𝒦) : R.S.A.X.PObj.levelVal 1 (F.xb k) ∈ R.S.A.X.PObj.smoothSet := by
  have h1 := (F.germ G).maps_gb k G.zero_mem
  have h2 : (F.Tb k).chart.φ ((F.Tb k).chart.φ.symm (F.gb k 0)) = F.gb k 0 := (F.Tb k).chart.φ.apply_symm_apply h1
  have h3 : (F.Tb k).chart.φ.symm (F.gb k 0) ∈ R.S.A.X.PObj.smoothSet := by
    refine (R.S.A.X.PObj.mem_smoothSet_iff (F.Tb k).chart.isChart ((F.Tb k).chart.φ.symm_mapsTo h1)).2 ?_
    change (F.Tb k).chart.φ ((F.Tb k).chart.φ.symm (F.gb k 0)) ∈ (F.Xb k).Sp.smooth
    rw [h2]
    exact (G.smooth_gb k).mem_smooth G.zero_mem (Submodule.zero_mem _)
  exact (F.germ G).ptb_zero k ▸ h3

theorem UnionSetup.restrictsToPart_at {x : R.S.A.X.PObj.Level 1} {𝒦 : Type} {F : UnionSetup R x 𝒦} {U : Set (F.X.Var 0)} (G : F.GermDom U) (k : 𝒦) {u₀ : F.X.Var 0} (hu : u₀ ∈ U) {y y' : R.S.A.Obj} (hy : y = (F.germ G).pt u₀) (hy' : y' = (F.germ G).ptb k u₀) :
    RestrictsToPart F.T (F.Tb k) y y' (F.partSet k y) fun w w' => (((F.germ G).cb k) w').2 = (F.germ G).n k u₀ ((F.germ G).c w).2 := by
  subst hy hy'
  exact restrictsToPart_germ G k hu

theorem RestrictsToPart.congr_set {x x' : R.S.A.Obj} {T : ChartTriv R x} {T' : ChartTriv R x'} {y y' : R.S.A.Obj} {W W' : Set (T.bld y).dom.S} {Rel : R.S.A.W → R.S.A.W → Prop} (h : RestrictsToPart T T' y y' W Rel) (hW : W = W') : RestrictsToPart T T' y y' W' Rel := hW ▸ h

/-- **The sign of the operator at a part, carried along a morphism to another chart.** The decoration `(d ∘ i⁻¹) ∘ f` over `x'` gives the sign of the decoration `d ∘ θ` over `x` for an automorphism `θ`. -/
theorem exists_part_sign {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) {o : DecoOrientation hF bp} {hsec : R.S.A.B.HasScPlusSectionsThrough} (ho : IsLawful hsec par o)
    {y : R.S.A.Obj} {x x' : R.S.A.X.PObj.Level 1} (T : ChartTriv R y) (T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x')) (hV : R.S.A.X.PObj.levelVal 1 x ∈ T.V) (φ : R.S.A.Mor) (hφ : φ ∈ R.S.A.X.PMor.levelSet 1)
    (hx : R.S.A.X.PObj.levelVal 1 x = R.S.A.X.src φ) (hy : R.S.A.X.PObj.levelVal 1 x' = R.S.A.X.tgt φ) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hys' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet)
    {w : Building H 3 (δ.δ 0).δ} (i : Building.Iso w (T.bld (R.S.A.X.PObj.levelVal 1 x))) (f : Building.Iso w (T'.bld (R.S.A.X.PObj.levelVal 1 x'))) (d : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) :
    ∃ θ : Building.Iso (T.bld (R.S.A.X.PObj.levelVal 1 x)) (T.bld (R.S.A.X.PObj.levelVal 1 x)), ∀ {L : Op R x} {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)}, (∃ S ∈ p.linSet R.F, Polyfold.SBLocalization.Reads p L S) → Surjective L → Module.finrank ℝ (LinearMap.ker L) = m →
      blockSignOf hΦ o x' T' ((d.map i.symm).map f) (conjOp φ hφ hx hy L) = blockSignOf hΦ o x (T.move hV) (d.map θ) L := by
  have k0 : Deco.Along (ChartTriv.morIso (T := T.move hV) (T' := T') φ hx.symm hy.symm (T.move hV).mem T'.mem) (d.map ((i.symm.trans f).trans (ChartTriv.morIso (T := T.move hV) (T' := T') φ hx.symm hy.symm (T.move hV).mem T'.mem).symm)) ((d.map i.symm).map f) :=
    Deco.along_cancel ((Deco.Along.map i.symm d).trans (Deco.Along.map f _))
  exact ⟨_, fun hL h1 h2 => blockSignOf_conjOp hΦ ho (T := T.move hV) (T' := T') φ hφ hx hy hys hys' k0 hL h1 h2⟩

/-- **The sign in another chart at the same object.** -/
theorem exists_unit_sign {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) {o : DecoOrientation hF bp} {hsec : R.S.A.B.HasScPlusSectionsThrough} (ho : IsLawful hsec par o)
    {x : R.S.A.X.PObj.Level 1} (T T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (e : Deco bp (T'.bld (R.S.A.X.PObj.levelVal 1 x))) :
    ∃ e' : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x)), (e'.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = e.N.map (T'.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit ∧ e'.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = e.P.map (T'.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit) ∧
      ∀ L : Op R x, blockSignOf hΦ o x T e' L = blockSignOf hΦ o x T' e L := by
  have h := Deco.Along.map (ChartTriv.morIso (T := T') (T' := T) (R.S.A.X.unit (R.S.A.X.PObj.levelVal 1 x)) (R.S.A.X.src_unit _) (R.S.A.X.tgt_unit _) T'.mem T.mem) e
  exact ⟨_, h.orbits, fun L => ho.blockSignOf_unit hΦ hys h L⟩

/-! ## 2. The sign at an object of the germ -/

set_option maxHeartbeats 2000000 in
-- the types of the operators in the charts are large
variable (par) in
/-- **The sign formula at an object `x' = g(u₀)` of the germ of `F`**, for given decorations `d_k` of the parts: there are automorphisms `θ_k` of the parts and a decoration `e` of the building with the ends in the order `P₂ P₁`, `N₂ N₁` such that the formula holds for all operators which are related along `u ↦ g(u₀ + u)`. -/
def UnionSetup.HasSignAt {Φ : Q → EuclideanSpace ℝ (Fin m)} (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ) (o : DecoOrientation hF bp) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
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
          (∀ k, Surjective (Lb k)) → (∀ k, finrank ℝ (LinearMap.ker (Lb k)) = m) → (∀ k, dMark R hΦ '' kerCarrier (Lb k) = univ) →
            blockSignOf hΦ o x' (F.T.move hV) e L = faceSign (emptyMatching _ _) (db 0) (db 1) par * blockSignOf hΦ o (xb' 0) ((F.Tb 0).move (hVb 0)) ((db 0).map (θ 0)) (Lb 0) *
              blockSignOf hΦ o (xb' 1) ((F.Tb 1).move (hVb 1)) ((db 1).map (θ 1)) (Lb 1) * blockSignOf hΦ o (xb' 2) ((F.Tb 2).move (hVb 2)) ((db 2).map (θ 2)) (Lb 2)

set_option maxHeartbeats 4000000 in
-- the types of the operators in the charts are large
/-- **The sign of a union at an object `x' = g(u₀)` of the germ of `F`.** There are automorphisms `θ_k` of the parts and a decoration `e` of the building with the ends in the order `P₂ P₁`, `N₂ N₁` such that the sign formula holds for all operators which are related along `u ↦ g(u₀ + u)`. -/
theorem IsBlockUnionSetup.exists_at {Φ : Q → EuclideanSpace ℝ (Fin m)} {hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ Φ} {Cls : Building H 3 (δ.δ 0).δ → Prop} {o : DecoOrientation hF bp} (h : IsBlockUnionSetup par hΦ Cls o) (ha : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
    {hsec : R.S.A.B.HasScPlusSectionsThrough} {par' : orbits H → ZMod 2} (ho : IsLawful hsec par' o) {x : R.S.A.X.PObj.Level 1} (F : UnionSetup R x (Fin 3)) {U : Set (F.X.Var 0)} (G : F.GermDom U) (hi : range (F.e 0) ∩ range (F.e 1) = range (F.e 2)) (hcov : range (F.e 0) ∪ range (F.e 1) = univ)
    {u₀ : F.X.Var 0} (hu : u₀ ∈ U) (h₀ : u₀ ∈ F.X.Var.smooth) (hO : F.X.var u₀ = F.X.center + F.X.ins 0 u₀) {x' : R.S.A.X.PObj.Level 1} (hx : R.S.A.X.PObj.levelVal 1 x' = (F.germ G).pt u₀) {xb' : Fin 3 → R.S.A.X.PObj.Level 1} (hxb : ∀ k, R.S.A.X.PObj.levelVal 1 (xb' k) = (F.germ G).ptb k u₀)
    (hV : R.S.A.X.PObj.levelVal 1 x' ∈ F.T.V) (hVb : ∀ k, R.S.A.X.PObj.levelVal 1 (xb' k) ∈ (F.Tb k).V) (hys : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ k, R.S.A.X.PObj.levelVal 1 (xb' k) ∈ R.S.A.X.PObj.smoothSet)
    (hCls : Cls (F.T.bld (R.S.A.X.PObj.levelVal 1 x'))) (hcyl : ∀ z, ¬ (F.T.bld (R.S.A.X.PObj.levelVal 1 x')).data.IsTrivialCyl z) (hN : ((F.Tb 2).bld (R.S.A.X.PObj.levelVal 1 (xb' 2))).data.neg = ∅) (hP : ((F.Tb 2).bld (R.S.A.X.PObj.levelVal 1 (xb' 2))).data.pos = ∅)
    (db : ∀ k, Deco bp ((F.Tb k).bld (R.S.A.X.PObj.levelVal 1 (xb' k)))) :
    UnionSetup.HasSignAt par hΦ o ha G hu h₀ hx hxb hV hVb hys hyb db := by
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
  obtain ⟨σ, hσ, h1, h2, h3⟩ := F.exists_related_recentre hF hsec ha hF.2.isScSmooth.1 G hu h₀ hO hx hxb F' G' hV hW hys hyb' hyb
  have hNc : (Building.part pc).data.neg = ∅ := eq_empty_of_forall_notMem fun z hz => notMem_empty _ (hN.subset ((i2.mem_neg z).2 hz))
  have hPc : (Building.part pc).data.pos = ∅ := eq_empty_of_forall_notMem fun z hz => notMem_empty _ (hP.subset ((i2.mem_pos z).2 hz))
  obtain ⟨f₁, f₂, fc, e, e1, e2, e3⟩ := h (α := F.T.bld (R.S.A.X.PObj.levelVal 1 x')) (F.bld_top _) hCls hcyl p0 p1 pc (F.partSet_union hcov _) hNc hPc ((db 0).map i0.symm) ((db 1).map i1.symm) ((db 2).map i2.symm) hys F' g (fun k => by
    refine (hg k).trans ?_
    fin_cases k
    · rfl
    · rfl
    · exact hin.symm) G'
  obtain ⟨θ₀, s0⟩ := exists_part_sign hΦ ho (F.Tb 0) (F'.Tb 0) (hVb 0) (σ 0) (hσ 0) (h1 0) (h2 0) (hyb 0) (hyb' 0) i0 f₁ (db 0)
  obtain ⟨θ₁, s1⟩ := exists_part_sign hΦ ho (F.Tb 1) (F'.Tb 1) (hVb 1) (σ 1) (hσ 1) (h1 1) (h2 1) (hyb 1) (hyb' 1) i1 f₂ (db 1)
  obtain ⟨θ₂, s2⟩ := exists_part_sign hΦ ho (F.Tb 2) (F'.Tb 2) (hVb 2) (σ 2) (hσ 2) (h1 2) (h2 2) (hyb 2) (hyb' 2) i2 fc (db 2)
  obtain ⟨e', ku, su⟩ := exists_unit_sign hΦ ho (F.T.move hV) F'.T hys e
  have o0 := (Deco.Along.map i0.symm (db 0)).orbits
  have o1 := (Deco.Along.map i1.symm (db 1)).orbits
  refine ⟨Fin.cons θ₀ (Fin.cons θ₁ (Fin.cons θ₂ finZeroElim)), e', ku.1.trans (e1.trans (congrArg₂ _ o1.1 o0.1)), ku.2.trans (e2.trans (congrArg₂ _ o1.2 o0.2)), fun L Lb hrel hL hLb a1 a2 a3 => ?_⟩
  obtain ⟨r1, r2, r3⟩ := h3 hrel hL hLb
  have main := e3 hys hyb' L _ r1 r2 r3 (fun k => surjective_conjOp _ (hσ k) (h1 k) (h2 k) (a1 k)) (fun k => (finrank_ker_conjOp _ (hσ k) (h1 k) (h2 k)).trans (a2 k)) (fun k => by
    rw [kerCarrier_conjOp, image_image]
    refine Eq.trans ?_ (a3 k)
    exact image_congr fun α _ => dMark_tangentMor hΦ (σ k) α)
  have sf := faceSign_empty_congr (par := par) (d := db 0) (d' := db 1) o0.2 o1.1
  rw [s0 (hLb 0) (a1 0) (a2 0), s1 (hLb 1) (a1 1) (a2 1), s2 (hLb 2) (a1 2) (a2 2), sf] at main
  exact (su L).trans main

end SFT
