import SFT.Building.FilledNecksSrc
import SFT.Building.FilledFredholmCentre
import SFT.Building.FilledFredholmRestrict

/-!
# The filled section in the variables of the patching, as one sc-smooth map

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

`filN m b (c, x)` is the filled section on the level `m` in the variables `b = (r, (c^x, c^y)_z, a)` and `(c, x)`, `x` a section which vanishes at all ends. Here these maps are the level maps of one map.

* `srcE`: the point of `KSrc` with the variables `(b, (c, x))`; `isScSmooth_srcE`, `srcE_zero`.
* `filE f`: the filled section `(b, (c, x)) ↦ Sh_{-ϑ} f(srcE (b, c, x))`; `isScSmooth_filE`.
* **`eventually_filN`**: near the centre `filN m b x` is the level map of `filE f` on the level `m`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

variable (𝒜 h) in
/-- The sc-Banach space of the sections which vanish at all ends. -/
abbrev secFS : ScBanach := EndBundle.sec (mapBundle 𝒜 h).isMatched_free 3 (Nat.le_succ 2)

variable (𝒜 h) in
/-- **The space of the variables** `(c, x)`. -/
abbrev VarS : ScBanach := (ScBanach.const (CV X 𝒜 h)).prod (secFS 𝒜 h)

variable (𝒜 h) in
/-- The space of all variables `(b, (c, x))`. -/
abbrev AllS : ScBanach := ScBanach.paramProd (PV X) (VarS 𝒜 h)

variable {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))}
  (M : ∀ j, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 j) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j)) (χ : Pr X.B → ℝ → ℝ) (x₀ : ∀ m, secF 𝒜 h m)
  (Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h))

/-! ## 1. The levels of the change of variables -/

/-- The parameters `n`, linear in `(b, c)`. -/
def nL : (PV X × CV X 𝒜 h) →L[ℝ] NPar X.B :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => (fun z => ((q.1.2.1 z).1, ((q.1.2.1 z).2, ((q.2.1 z).1, (q.2.1 z).2))), q.2.2.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The twists, linear in `c`. -/
def thL : CV X 𝒜 h →L[ℝ] (Pr X.B → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := thB
      map_add' := fun a b => funext fun j => by cases j <;> simp [thB]
      map_smul' := fun r a => funext fun j => by cases j <;> simp [thB] }

variable {x₀} (hx₀ : ∀ m, (secFS 𝒜 h).incl m (x₀ (m + 1)) = x₀ m)

include hx₀ in
theorem toBase_x₀ (m : ℕ) : (secFS 𝒜 h).toBase m (x₀ m) = x₀ 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← ih, ← hx₀ m, ScScale.toBase_succ]

include hx₀ in
theorem x₀_smooth : (x₀ 0 : (secFS 𝒜 h) 0) ∈ (secFS 𝒜 h).smooth := (ScScale.mem_smooth_iff _).2 fun m => ⟨x₀ m, toBase_x₀ hx₀ m⟩

include hx₀ in
theorem toBase_shF (m : ℕ) (c : CV X 𝒜 h) (x : secF 𝒜 h m) : (secFS 𝒜 h).toBase m (shF M χ x₀ m c x) = shF M χ x₀ 0 c ((secFS 𝒜 h).toBase m x) := by
  let S := (pairSystem (h := h) 𝒯).secShear M χ (thB c)
  let S' : ScOperator (secFS 𝒜 h) (secFS 𝒜 h) := S
  have h1 : (secFS 𝒜 h).toBase m (HSub.hSub (α := secF 𝒜 h m) (β := secF 𝒜 h m) (S' m (x + x₀ m)) (x₀ m)) = S' 0 ((secFS 𝒜 h).toBase m x + x₀ 0) - x₀ 0 := by
    rw [map_sub, S'.toBase_comm, map_add, toBase_x₀ hx₀]
  exact h1

include hx₀ in
theorem toBase_secV (m : ℕ) (c : CV X 𝒜 h) (x : secF 𝒜 h m) :
    (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)).toBase m (secV M χ x₀ m c x) = secV M χ x₀ 0 c ((secFS 𝒜 h).toBase m x) := by
  have h1 := (splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2)).toBase_comm m (c.2.2.2, shF M χ x₀ m c x)
  refine h1.trans (congrArg ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2)) 0) ?_)
  exact (ScBanach.prod_toBase _ _ m _).trans (Prod.ext (ScBanach.const_toBase _ m _) (toBase_shF M χ hx₀ m c x))

variable (x₀)

/-- **The point of `KSrc`** with the variables `(b, (c, x))`. -/
def srcE (q : (AllS 𝒜 h) 0) : (KSrc X 𝒜 h) 0 :=
  ((q.1.1, q.1.2.2, Φ 0 (SecSp.cen 𝒜 h X.v₀ + mkM 𝒜 h 0 (nL (q.1, q.2.1), secV M χ x₀ 0 q.2.1 q.2.2))), q.2.1.2.2.1)

variable {x₀}

include hx₀ in
/-- `srcB` in the variables of the patching. -/
theorem srcB_varN_eq (m : ℕ) (b : ↥(pvQ X)) (x : CV X 𝒜 h × secF 𝒜 h m) : srcB 𝒜 h Φ m (kPV b) (varN M χ x₀ m b x) = srcE M χ x₀ Φ ((AllS 𝒜 h).toBase m (b.1, x)) := by
  have e : (AllS 𝒜 h).toBase m (b.1, x) = (b.1, (x.1, (secFS 𝒜 h).toBase m x.2)) := by
    rw [ScBanach.paramProd_toBase]
    exact Prod.ext rfl ((ScBanach.prod_toBase _ _ m _).trans (Prod.ext (ScBanach.const_toBase _ m _) rfl))
  have e1 : (SecSp 𝒜 h).toBase m (mkM 𝒜 h m (nB b x.1, secV M χ x₀ m x.1 x.2)) = mkM 𝒜 h 0 (nL (b.1, x.1), secV M χ x₀ 0 x.1 ((secFS 𝒜 h).toBase m x.2)) :=
    (ScBanach.prod_toBase _ _ m _).trans (Prod.ext (ScBanach.const_toBase _ m _) (toBase_secV M χ hx₀ m x.1 x.2))
  rw [e]
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  exact congrArg (fun w => Φ 0 (SecSp.cen 𝒜 h X.v₀ + w)) e1

/-! ## 2. Smoothness -/

variable {χ} (hχ : ∀ j, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 j).s₀ (χ j))

/-- The linear part `(b, (c, x)) ↦ x`. -/
def getX : ScOperator (AllS 𝒜 h) (secFS 𝒜 h) := ⟨fun m => (ContinuousLinearMap.snd ℝ (CV X 𝒜 h) (secF 𝒜 h m)).comp (ContinuousLinearMap.snd ℝ (PV X) (CV X 𝒜 h × secF 𝒜 h m)), fun _ _ => rfl⟩

/-- A linear map of `(b, c)` as an sc-operator. -/
def getL {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (l : (PV X × CV X 𝒜 h) →L[ℝ] V) : ScOperator (AllS 𝒜 h) (ScBanach.const V) :=
  ⟨fun m => l.comp ((ContinuousLinearMap.fst ℝ (PV X) (CV X 𝒜 h × secF 𝒜 h m)).prod ((ContinuousLinearMap.fst ℝ (CV X 𝒜 h) (secF 𝒜 h m)).comp (ContinuousLinearMap.snd ℝ (PV X) (CV X 𝒜 h × secF 𝒜 h m)))), fun _ _ => rfl⟩

lemma isScDomain_all : IsScDomain (AllS 𝒜 h) univ :=
  (show IsRelOpenInQuadrant _ univ univ from ⟨isPartialQuadrant_univ _, univ, isOpen_univ, (inter_univ _).symm⟩).isScDomain

include hx₀ hχ in
/-- **The change of variables is sc-smooth.** -/
theorem isScSmooth_srcE : IsScSmooth (E := AllS 𝒜 h) (F := KSrc X 𝒜 h) univ (srcE M χ x₀ Φ) := by
  have hd := isScDomain_all (X := X) (𝒜 := 𝒜) (h := h)
  have c0 := isScSmooth_const_of_mem_smooth (G := AllS 𝒜 h) hd (x₀_smooth hx₀)
  have h1 := (getL (X := X) (𝒜 := 𝒜) (h := h) (thL.comp (ContinuousLinearMap.snd ℝ (PV X) (CV X 𝒜 h)))).isScSmooth hd
  have h2 := ((getX (X := X) (𝒜 := 𝒜) (h := h)).isScSmooth hd).add hd c0
  have h3 := (isScSmooth_family_comp hd isOpen_univ ((pairSystem (h := h) 𝒯).linAction_secShear M hχ).fam h1 h2 fun _ _ => mem_univ _).sub hd c0
  let w : (PV X × CV X 𝒜 h) →L[ℝ] (mapBundle 𝒜 h).nodVal := (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  have h4 := ((getL (X := X) (𝒜 := 𝒜) (h := h) w).isScSmooth hd).scPair hd h3
  have h5 := IsScSmooth.comp hd (isScDomain_univ _) ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2)).toScOperator.isScSmooth (isScDomain_univ _)) h4 fun _ _ => mem_univ _
  have h6 := ((getL (X := X) (𝒜 := 𝒜) (h := h) nL).isScSmooth hd).scPair hd h5
  have c1 : SecSp.cen 𝒜 h X.v₀ ∈ (SecSp 𝒜 h).smooth := (ScScale.mem_smooth_iff _).2 fun m => ⟨mkM 𝒜 h m (ZSp.par X.v₀, 0), (ScBanach.prod_toBase _ _ m _).trans (Prod.ext (ScBanach.const_toBase _ m _) (map_zero _))⟩
  have h7 := (isScSmooth_const_of_mem_smooth (G := AllS 𝒜 h) hd c1).add hd h6
  have h8 := IsScSmooth.comp hd (isScDomain_univ _) (Φ.isScSmooth (isScDomain_univ _)) h7 fun _ _ => mem_univ _
  let r : (PV X × CV X 𝒜 h) →L[ℝ] (Fin X.B.top → ℝ) := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let a : (PV X × CV X 𝒜 h) →L[ℝ] (FloorNode X.B → ℂ) := (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))
  let v : (PV X × CV X 𝒜 h) →L[ℝ] X.𝓕.DefPar := (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  exact (((getL (X := X) (𝒜 := 𝒜) (h := h) r).isScSmooth hd).scPair hd (((getL (X := X) (𝒜 := 𝒜) (h := h) a).isScSmooth hd).scPair hd h8)).scPair hd ((getL (X := X) (𝒜 := 𝒜) (h := h) v).isScSmooth hd)

/-- **The filled section in the variables of the patching**, `(b, (c, x)) ↦ Sh_{-ϑ} f(srcE (b, c, x))`. -/
def filE (χ : Pr X.B → ℝ → ℝ) (x₀ : ∀ m, secF 𝒜 h m) (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (q : (AllS 𝒜 h) 0) : ((mapBundle 𝒜 h.free).sp 2 le_rfl) 0 :=
  (pairSystem (h := h) 𝒯).formShear M χ (-thB q.2.1) 0 (((mapBundle 𝒜 h).formsFree le_rfl 0).symm (f (srcE M χ x₀ Φ q)))

/-- The domain of `filE`. -/
def domE (χ : Pr X.B → ℝ → ℝ) (x₀ : ∀ m, secF 𝒜 h m) (W : Set ((KSrc X 𝒜 h) 0)) : Set ((AllS 𝒜 h) 0) := srcE M χ x₀ Φ ⁻¹' W ∩ pvQ X ×ˢ univ

variable {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-- The partial quadrant of the parameters. -/
theorem isPartialQuadrant_pvQ : IsPartialQuadrant (ScBanach.const (PV X)) (pvQ X) :=
  isPartialQuadrant_of_surjective (LinearMap.fst ℝ (Fin X.B.top → ℝ) ((IfacePair X.B → ℝ × ℝ) × (FloorNode X.B → ℂ))) LinearMap.fst_surjective

include hx₀ hχ in
theorem isRelOpen_domE (hW : IsOpen W) : IsRelOpenInQuadrant (AllS 𝒜 h) (pvQ X ×ˢ univ) (domE M Φ χ x₀ W) :=
  ⟨isPartialQuadrant_pvQ.prod_univ _, _, hW.preimage (continuous_of_isScSmooth (isScSmooth_srcE M Φ hx₀ hχ)), rfl⟩

include hx₀ hχ in
theorem isScSmooth_filE (hf : IsReadSection Fc D f W s₂) : IsScSmooth (E := AllS 𝒜 h) (F := (mapBundle 𝒜 h.free).sp 2 le_rfl) (domE M Φ χ x₀ W) (filE M Φ χ x₀ f) := by
  have hd := (isRelOpen_domE M Φ hx₀ hχ hf.isOpen).isScDomain
  have h1 := IsScSmooth.comp hd (isRelOpen_kquad hf.isOpen).isScDomain hf.smooth (IsScSmooth.of_subset hd (subset_univ _) (isScSmooth_srcE M Φ hx₀ hχ)) fun q hq => ⟨hq.1, hq.2.1⟩
  have h2 := IsScSmooth.comp hd (isScDomain_univ _) (((mapBundle 𝒜 h).formsFree le_rfl).symm.toScOperator.isScSmooth (isScDomain_univ _)) h1 fun _ _ => mem_univ _
  exact isScSmooth_family_comp hd isOpen_univ ((pairSystem (h := h) 𝒯).linAction_formShear M hχ).fam ((getL (X := X) (𝒜 := 𝒜) (h := h) (-(thL.comp (ContinuousLinearMap.snd ℝ (PV X) (CV X 𝒜 h))))).isScSmooth hd) h2 fun _ _ => mem_univ _

/-! ## 3. The levels -/

include hx₀ hχ in
/-- **Near the centre `filN` on the level `m` is the level map of `filE`.** -/
theorem eventually_filN (hf : IsReadSection Fc D f W s₂) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k) (m : ℕ) :
    ∃ ε > 0, ∀ᶠ b in 𝓝 (pv₀ X), ∀ x : CV X 𝒜 h × secF 𝒜 h m, ‖x‖ < ε → (AllS 𝒜 h).toBase m (b.1, x) ∈ domE M Φ χ x₀ W ∧
      ((mapBundle 𝒜 h.free).sp 2 le_rfl).toBase m (filN M χ x₀ Φ f m b x) = filE M Φ χ x₀ f ((AllS 𝒜 h).toBase m (b.1, x)) := by
  have h0 : srcE M χ x₀ Φ ((AllS 𝒜 h).toBase m ((pv₀ X).1, 0)) = kcen X 𝒜 h := by
    rw [← srcB_varN_eq M χ Φ hx₀ m (pv₀ X) 0, varN_zero M x₀ hχ m]
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
    change Φ 0 (SecSp.cen 𝒜 h X.v₀ + (SecSp 𝒜 h).toBase m (mkM 𝒜 h m (0, 0))) = _
    rw [show ((0, 0) : NPar X.B × secM 𝒜 h m) = 0 from rfl, map_zero, map_zero, add_zero, proj_cen C hΦ]; rfl
  have hc : Continuous fun q : ↥(pvQ X) × (CV X 𝒜 h × secF 𝒜 h m) => srcE M χ x₀ Φ ((AllS 𝒜 h).toBase m (q.1.1, q.2)) :=
    (continuous_of_isScSmooth (isScSmooth_srcE M Φ hx₀ hχ)).comp (((AllS 𝒜 h).toBase m).continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have h1 : ∀ᶠ q : ↥(pvQ X) × (CV X 𝒜 h × secF 𝒜 h m) in 𝓝 (pv₀ X, 0), srcE M χ x₀ Φ ((AllS 𝒜 h).toBase m (q.1.1, q.2)) ∈ W :=
    hc.continuousAt.eventually (hf.isOpen.mem_nhds (by change srcE M χ x₀ Φ ((AllS 𝒜 h).toBase m ((pv₀ X).1, 0)) ∈ W; rw [h0]; exact hf.cen_mem))
  rw [nhds_prod_eq, eventually_prod_iff] at h1
  obtain ⟨pa, ha, pb, hb, hab⟩ := h1
  obtain ⟨ε, hε, hb'⟩ := Metric.eventually_nhds_iff.1 hb
  refine ⟨ε, hε, ?_⟩
  filter_upwards [ha] with b b1 x hx
  have h2 : srcE M χ x₀ Φ ((AllS 𝒜 h).toBase m (b.1, x)) ∈ W := hab b1 (hb' (by rw [dist_zero_right]; exact hx))
  have e : (AllS 𝒜 h).toBase m (b.1, x) = (b.1, (x.1, (secFS 𝒜 h).toBase m x.2)) := by
    rw [ScBanach.paramProd_toBase]
    exact Prod.ext rfl ((ScBanach.prod_toBase _ _ m _).trans (Prod.ext (ScBanach.const_toBase _ m _) rfl))
  refine ⟨⟨h2, by rw [e]; exact ⟨b.2, mem_univ _⟩⟩, ?_⟩
  have h3 : srcM 𝒜 h Φ m (kPV b) (varN M χ x₀ m b x) ∈ (KSrc X 𝒜 h).lvlSet (W ∩ kquad X 𝒜 h) m := by
    change (KSrc X 𝒜 h).toBase m (srcM 𝒜 h Φ m (kPV b) (varN M χ x₀ m b x)) ∈ W ∩ kquad X 𝒜 h
    rw [toBase_srcM, srcB_varN_eq M χ Φ hx₀]; exact ⟨h2, by rw [e]; exact b.2⟩
  have h4 : ((mapBundle 𝒜 h).sp 2 le_rfl).toBase m (filM Φ f m (kPV b) (varN M χ x₀ m b x)) = f (srcE M χ x₀ Φ ((AllS 𝒜 h).toBase m (b.1, x))) := by
    rw [← srcB_varN_eq M χ Φ hx₀, ← toBase_srcM]; exact (hf.smooth 1).isSc0.toBase_levelMap h3
  let S : ScOperator ((mapBundle 𝒜 h.free).sp 2 le_rfl) ((mapBundle 𝒜 h.free).sp 2 le_rfl) := (pairSystem (h := h) 𝒯).formShear M χ (-thB x.1)
  let I : ScIso ((mapBundle 𝒜 h.free).sp 2 le_rfl) ((mapBundle 𝒜 h).sp 2 le_rfl) := (mapBundle 𝒜 h).formsFree le_rfl
  refine (S.toBase_comm m _).trans ?_
  refine Eq.trans (congrArg (S 0) ((I.symm_toBase_comm m _).trans (congrArg (I 0).symm h4))) ?_
  rw [filE, e]
  rfl

end SFT.Filler
