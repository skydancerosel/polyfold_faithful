import SFT.Orientation.PairEnds
import SFT.Building.FilledFredholm
import SFT.Filler.SectionFredholmCR

/-!
# The ends of the linearized filled section at a building

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4 and §4.5; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definition 3.1.7; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3, §11 and §18.3.

Let `f` be the filled section in the coordinates by sections near a building, `KSrc` the space of the parameters `((r, a, k), v)`, where `k` runs through the sections with matching asymptotic constants which satisfy the linear conditions of the anchors and of the constraints. The linearization at the building
is, on the sections without a change of the asymptotic constants, the operator `∂̄ + A` of the building up to a compact operator. The anchors and the constraints lie outside the discs around the punctures and the nodal points; so sections with support in the discs satisfy the linear conditions.

The difference between `J` along the building and `J` along the periodic orbit is a coefficient of a first order term, which is not compact. The extensions and restrictions are therefore taken in frames in which `J` is constant (`Frame`, `FramePairs`); in them the difference to the model is compact.

* **`IsReadSection.exists_scDeriv_sec`**: `Df(0)((0, 0, k), 0) = (∂̄ + A) k + Z k` with an sc⁺-operator `Z`, for all `k` without a change of the asymptotic constants.
* `SurfaceEnds.transfer`: the ends of an operator are the ends of any operator which differs from it by a compact operator on the sections near the ends.
* `secIncl`, `secRest`: the inclusion of the sections which vanish at all ends into `KSrc`, and the part of an element of `KSrc` which vanishes at all ends; `secRest_secIncl`: `secRest (secIncl x) = x`, if `x` vanishes outside the discs.
* **`IsReadSection.exists_surfaceEnds`**: `Df(0)` on `KSrc` satisfies `SurfaceEnds` for all necks of the building, with the cylinders over the periodic orbits as models.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm (Ambient IsSymm IsLoopSmooth kerLoops)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

/-! ## 1. Ends up to compact operators -/

namespace SFT.Orientation

variable {𝒩 : Type*} {X Y W : 𝒩 → Type*} [∀ n, NormedAddCommGroup (X n)] [∀ n, NormedSpace ℝ (X n)] [∀ n, NormedAddCommGroup (Y n)] [∀ n, NormedSpace ℝ (Y n)] [∀ n, NormedAddCommGroup (W n)] [∀ n, NormedSpace ℝ (W n)]
variable {E E₁ F F₁ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
variable {D : ∀ n, (X n × W n) →L[ℝ] Y n} {ψ : ∀ n, ℝ → X n →L[ℝ] X n} {e : ∀ n, X n →L[ℝ] E} {e' : ∀ n, Y n →L[ℝ] F} {r : ∀ n, E →L[ℝ] X n}

/-- **The ends of an operator are the ends of any operator which differs from it by a compact operator on the sections near the ends.** Here `j`, `i` are maps to larger spaces, `q` is a left inverse of `j` on the sections near the ends. -/
theorem SurfaceEnds.transfer {T : E →L[ℝ] F} (h : SurfaceEnds T D ψ e e' r) {T₁ : E₁ →L[ℝ] F₁} {j : E →L[ℝ] E₁} {q : E₁ →L[ℝ] E} {i : F →L[ℝ] F₁} (hT : ∀ n, IsCompactOperator (T₁ ∘L j ∘L e n - i ∘L T ∘L e n)) (hq : ∀ n x, q (j (e n x)) = e n x) :
    SurfaceEnds T₁ D ψ (fun n => j ∘L e n) (fun n => i ∘L e' n) (fun n => r n ∘L q) where
  ext := fun n => by
    have e1 : T₁ ∘L j ∘L e n - (i ∘L e' n) ∘L D n ∘L ContinuousLinearMap.inl ℝ (X n) (W n) = (T₁ ∘L j ∘L e n - i ∘L T ∘L e n) + i ∘L (T ∘L e n - e' n ∘L D n ∘L ContinuousLinearMap.inl ℝ (X n) (W n)) := ContinuousLinearMap.ext fun x => by
      change T₁ (j (e n x)) - i (e' n (D n (x, 0))) = (T₁ (j (e n x)) - i (T (e n x))) + i (T (e n x) - e' n (D n (x, 0)))
      rw [map_sub]; abel
    exact e1 ▸ (hT n).add ((h.ext n).clm_comp i)
  res_self := fun n => (h.res_self n).mono fun R hR x => by
    change ψ n R (r n (q (j (e n x)))) = _
    rw [hq, hR]
  res_ne := fun n n' hn => (h.res_ne n n' hn).mono fun R hR x => by
    change ψ n R (r n (q (j (e n' x)))) = _
    rw [hq, hR]

end SFT.Orientation

/-! ## 2. The linearization on the sections -/

namespace SFT.Filler

open SFT SFT.Orientation BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord RetractBundle

/-- The derivative along a line in the domain exists and is the value of the linearization. -/
theorem hasDerivAt_scDeriv {X Y : ScBanach} {U : Set (X 0)} {f : X 0 → Y 0} (hf : IsSc1 U f) {x : X 1} (hx : X.toBase 1 x ∈ U) (v : X 1) (hl : ∀ᶠ t in 𝓝 (0 : ℝ), X.toBase 1 (x + t • v) ∈ U) :
    HasDerivAt (fun t : ℝ => f (X.toBase 1 (x + t • v))) (scDeriv U f x (X.toBase 1 v)) 0 := by
  have h1 := hf.isSc1With_scDeriv.hasFDerivWithinAt x hx
  have h2 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h3 : HasFDerivWithinAt (f ∘ X.toBase 1) ((scDeriv U f x).comp (X.toBase 1)) (X.lvlSet U 1) (x + (0 : ℝ) • v) := by rwa [zero_smul, add_zero]
  exact HasFDerivWithinAt.comp_hasDerivAt (l := f ∘ X.toBase 1) (0 : ℝ) h3 h2 hl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

variable (X 𝒜 h) in
/-- `k ↦ ((0, 0, k), 0)`. -/
def kIn : (kerSp X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0 :=
  (((0 : (kerSp X 𝒜 h) 0 →L[ℝ] (Fin X.B.top → ℝ)).prod ((0 : (kerSp X 𝒜 h) 0 →L[ℝ] (FloorNode X.B → ℂ)).prod (ContinuousLinearMap.id ℝ _))).prod (0 : (kerSp X 𝒜 h) 0 →L[ℝ] X.𝓕.DefPar))

theorem kIn_apply (k : (kerSp X 𝒜 h) 0) : kIn X 𝒜 h k = ((0, 0, k), 0) := rfl

/-- The line `kcen + t ((0, 0, k), 0)`. -/
theorem kcen_add_kIn (k : (kerSp X 𝒜 h) 0) (t : ℝ) : kcen X 𝒜 h + t • kIn X 𝒜 h k = lineK k t := by
  rw [← map_smul, kIn_apply]
  exact Prod.ext (Prod.ext (add_zero _) (Prod.ext (add_zero _) rfl)) (add_zero _)

variable {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₂ : ℝ}

/-- `v ↦ f(kcen + v)` is sc-smooth. -/
theorem IsReadSection.isScSmooth_tr (hf : IsReadSection Fc D f W s₂) {U : Set ((KSrc X 𝒜 h) 0)} (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) U) (hUW : ∀ v ∈ U, kcen X 𝒜 h + v ∈ W) :
    IsScSmooth (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U fun v => f (kcen X 𝒜 h + v) := by
  obtain ⟨-, G, hG, e⟩ := id hU
  have h1 : IsScSmooth (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) U fun v => kcen X 𝒜 h + v := (isScSmooth_const_of_mem_smooth hU.isScDomain (kcen_smooth X 𝒜 h)).add hU.isScDomain (isScSmooth_id hU.isScDomain)
  have hD : IsScDomain (KSrc X 𝒜 h) (W ∩ kquad X 𝒜 h) := (show IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) (W ∩ kquad X 𝒜 h) from ⟨hU.isPartialQuadrant, W, hf.isOpen, rfl⟩).isScDomain
  exact IsScSmooth.comp hU.isScDomain hD hf.smooth h1 fun v hv => ⟨hUW v hv, (kcen_add_mem v).2 (e ▸ hv).2⟩

/-- **The linearization at a building on the sections without a change of the asymptotic constants**: it is the operator `∂̄ + A`, up to an sc⁺-operator. The building need not be a solution. -/
theorem IsReadSection.exists_scDeriv_sec (hf : IsReadSection Fc D f W s₂) (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (hb : f (kcen X 𝒜 h) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth)
    {U : Set ((KSrc X 𝒜 h) 0)} (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) U) (h0 : 0 ∈ U) (hUW : ∀ v ∈ U, kcen X 𝒜 h + v ∈ W) :
    ∃ Z : ScPlus (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) ((mapBundle 𝒜 h).sp 2 le_rfl), ∀ {T : ScOperator (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) ((mapBundle 𝒜 h).sp 2 le_rfl)},
      (∀ m v y, (mapBundle 𝒜 h).ev le_rfl m y (T m v) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) (fun z => sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m z v) y) →
      ∀ k : (kerSp X 𝒜 h) 0, SecSp.par (kerIncl X 𝒜 h 0 k) = 0 → scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => f (kcen X 𝒜 h + v)) 0 (kIn X 𝒜 h k) =
        T 0 (SecSp.sect (kerIncl X 𝒜 h 0 k)) + Z.toScOperator 0 (SecSp.sect (kerIncl X 𝒜 h 0 k)) := by
  obtain ⟨Z, hZ⟩ := hf.exists_hasDerivAt_line hs hb
  refine ⟨Z, fun {T} hT k hk => ?_⟩
  have hg := (hf.isScSmooth_tr hU hUW).isSc1
  set L := scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => f (kcen X 𝒜 h + v)) 0
  let sc : (kerSp X 𝒜 h) 0 →L[ℝ] (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)) 0 := (ContinuousLinearMap.snd ℝ (NPar X.B) _).comp (kerIncl X 𝒜 h 0)
  let pr : (kerSp X 𝒜 h) 0 →L[ℝ] NPar X.B := (ContinuousLinearMap.fst ℝ (NPar X.B) (secM 𝒜 h 0)).comp (kerIncl X 𝒜 h 0)
  obtain ⟨Y, i, -, -, -, -, hi⟩ := exists_kernelSpace (G := kerSp X 𝒜 h) pr
  obtain ⟨y, rfl⟩ : k ∈ range (i 0) := (hi 0 k).2 hk
  have hc₁ : Continuous fun y : Y 0 => L (kIn X 𝒜 h (i 0 y)) := L.continuous.comp ((kIn X 𝒜 h).continuous.comp (i 0).continuous)
  have hc₂ : Continuous fun y : Y 0 => T 0 (sc (i 0 y)) + Z.toScOperator 0 (sc (i 0 y)) := ((T 0).continuous.comp (sc.continuous.comp (i 0).continuous)).add ((Z.toScOperator 0).continuous.comp (sc.continuous.comp (i 0).continuous))
  refine congrFun ((Y.denseRange_inclK 0 1).equalizer hc₁ hc₂ (funext fun w => ?_)) y
  change L (kIn X 𝒜 h (i 0 (Y.toBase 1 w))) = T 0 (sc (i 0 (Y.toBase 1 w))) + Z.toScOperator 0 (sc (i 0 (Y.toBase 1 w)))
  rw [← i.toBase_comm]
  have hk' : pr ((kerSp X 𝒜 h).toBase 1 (i 1 w)) = 0 := by rw [i.toBase_comm]; exact (hi 0 _).1 ⟨_, rfl⟩
  set k' := (kerSp X 𝒜 h).toBase 1 (i 1 w) with hkd
  let v : (KSrc X 𝒜 h) 1 := ((0, 0, i 1 w), 0)
  have ev : (KSrc X 𝒜 h).toBase 1 v = kIn X 𝒜 h k' := by
    refine (ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext ((ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext (ScBanach.const_toBase _ 1 _) ((ScBanach.prod_toBase _ _ 1 _).trans (Prod.ext (ScBanach.const_toBase _ 1 _) rfl)))) (ScBanach.const_toBase _ 1 _))
  have el : ∀ t : ℝ, (KSrc X 𝒜 h).toBase 1 (0 + t • v) = t • kIn X 𝒜 h k' := fun t => by rw [zero_add, map_smul, ev]
  have hl : ∀ᶠ t in 𝓝 (0 : ℝ), (KSrc X 𝒜 h).toBase 1 (0 + t • v) ∈ U := by
    obtain ⟨G, hG, e⟩ := hU.relOpen
    have h1 : Continuous fun t : ℝ => t • kIn X 𝒜 h k' := continuous_id.smul continuous_const
    have h2 := h1.tendsto 0
    rw [zero_smul] at h2
    filter_upwards [h2.eventually (hG.mem_nhds (e ▸ h0 : (0 : (KSrc X 𝒜 h) 0) ∈ G ∩ kquad X 𝒜 h).1)] with t ht
    rw [el, e]
    refine ⟨ht, fun m => ?_⟩
    change 0 ≤ t * 0
    rw [mul_zero]
  have hd := hasDerivAt_scDeriv hg (x := 0) (by rw [map_zero]; exact h0) v hl
  rw [ev] at hd
  simp only [el] at hd
  have hd' := hd.congr_of_eventuallyEq (f₁ := fun t => f (lineK k' t)) (Eventually.of_forall fun t => congrArg f (kcen_add_kIn k' t).symm)
  refine EndBundle.ev_inj (B := mapBundle 𝒜 h) (hℓ := le_rfl) (m := 0) fun y => ?_
  by_cases hy : y ∈ (endSystem δ X.hB).pts
  · rw [ev_of_pt hy, ev_of_pt hy]
  · have h1 := ((mapBundle 𝒜 h).ev le_rfl 0 y).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd'
    have h2 := h1.unique (hZ k' hk' y hy)
    refine h2.trans ?_
    rw [map_add, hT]
    exact congrArg (_ + ·) ((mapBundle 𝒜 h).ev_base (hℓ := le_rfl) (m := 1) (Z 0 (sc k')) y).symm

/-! ## 3. The sections which vanish at all ends -/

variable (X 𝒜 h) in
/-- **The inclusion of the sections which vanish at all punctures and nodal points** into `KSrc`; the projection onto the kernel of the linear conditions is the identity on the sections with support in the discs. -/
def secIncl : secF 𝒜 h 0 →L[ℝ] (KSrc X 𝒜 h) 0 := kIn X 𝒜 h ∘L kerProj X 𝒜 h 0 ∘L incF 𝒜 h 0

variable (X 𝒜 h) in
/-- **The part which vanishes at all punctures and nodal points**: the section `k` without its asymptotic constants and without its values at the nodes. -/
def secRest : (KSrc X 𝒜 h) 0 →L[ℝ] secF 𝒜 h 0 :=
  ContinuousLinearMap.snd ℝ (mapBundle 𝒜 h).nodVal (secF 𝒜 h 0) ∘L ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0).symm : _ →L[ℝ] _) ∘L ContinuousLinearMap.snd ℝ (NPar X.B) (secM 𝒜 h 0) ∘L kerIncl X 𝒜 h 0 ∘L
    ContinuousLinearMap.snd ℝ (FloorNode X.B → ℂ) ((kerSp X 𝒜 h) 0) ∘L ContinuousLinearMap.snd ℝ (Fin X.B.top → ℝ) ((FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0) ∘L ContinuousLinearMap.fst ℝ ((Fin X.B.top → ℝ) × (FloorNode X.B → ℂ) × (kerSp X 𝒜 h) 0) X.𝓕.DefPar

/-- The values of the section are the same. -/
theorem val_incF (x : secF 𝒜 h 0) (y : X.Srf.S) : SecSp.val (incF 𝒜 h 0 x) y = sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) 0 y x := by
  refine (splitNodes_sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 0 x y).trans ?_
  rw [map_zero]; exact add_zero _

/-- The section vanishes outside the discs around the punctures and the nodal points. -/
def OffDiscs (x : secF 𝒜 h 0) : Prop := ∀ y, (∀ z ∈ (endSystem δ X.hB).pts, y ∉ (X.𝓕.𝔅.chart z).symm '' closedBall 0 1) → sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) 0 y x = 0

/-- **A section with support in the discs satisfies the linear conditions**: the anchors and the points of the constraints lie outside the discs. -/
theorem conMap_incF {x : secF 𝒜 h 0} (hx : OffDiscs x) : conMap 𝒜 h X.K (incF 𝒜 h 0 x) = 0 := by
  refine (conMap_congr X.anchorsOff X.K (ξ' := 0) fun y _ hd => ?_).trans (map_zero _)
  rw [val_incF, hx y fun z hz => hd z ((mem_pts_iff X.hB).1 hz)]
  exact (map_zero (SecSp.valL 𝒜 h y)).symm

theorem kerIncl_secIncl {x : secF 𝒜 h 0} (hx : OffDiscs x) : kerIncl X 𝒜 h 0 (kerProj X 𝒜 h 0 (incF 𝒜 h 0 x)) = incF 𝒜 h 0 x := kerIncl_proj (conMap_incF hx)

theorem secRest_secIncl {x : secF 𝒜 h 0} (hx : OffDiscs x) : secRest X 𝒜 h (secIncl X 𝒜 h x) = x := by
  change ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0).symm (kerIncl X 𝒜 h 0 (kerProj X 𝒜 h 0 (incF 𝒜 h 0 x))).2).2 = x
  rw [kerIncl_secIncl hx]
  exact congrArg Prod.snd ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0).symm_apply_apply (0, x))

/-! ## 4. The ends of the linearization -/

variable {𝒩 : Type*} {V : 𝒩 → Type} [∀ n, NormedAddCommGroup (V n)] [∀ n, InnerProductSpace ℝ (V n)] [∀ n, FiniteDimensional ℝ (V n)]
variable {Φ₁ Φ₂ : ∀ n, (mapBundle 𝒜 h).free.Frame (V n) (mapTerm 𝒜 X.B.a X.B.u)} {J₀ : ∀ n, ComplexStr (V n)} {S : ∀ n, C(S¹, V n →L[ℝ] V n)} {w : 𝒩 → ℝ} [∀ n, FiniteDimensional ℝ (kerLoops (J₀ n) (S n))]

set_option maxHeartbeats 1600000 in
/-- **The ends of the linearized filled section at a building.** Let `Φ₁ n`, `Φ₂ n` be frames at the two points of the neck `n`, with the loops `S_n` and `S~_n(t) = -S_n(-t)`, and let the supports of the cut-off functions lie in the discs around these points. Then `Df(0)` on the space `KSrc`, with
the conditions of the anchors and of the constraints, satisfies `SurfaceEnds` for all necks, with the cylinders over the periodic orbits as models and for all cut-off functions which see only the ends. The extensions and the restrictions are given by their values (`EndTriple`). -/
theorem IsReadSection.exists_surfaceEnds (hf : IsReadSection Fc D f W s₂) (hs : ZSp.rest X.v₀ ∈ ((endSystem δ X.hB).sp (ℝ × RN X.N) 3 (Nat.le_succ 2)).smooth) (hb : f (kcen X 𝒜 h) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth)
    {U : Set ((KSrc X 𝒜 h) 0)} (hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) U) (h0 : 0 ∈ U) (hUW : ∀ v ∈ U, kcen X 𝒜 h + v ∈ W)
    (hΦ : FramePairs Φ₁ Φ₂ 0 J₀ S w) (hx : ∀ n n', (Φ₁ n).x ≠ (Φ₂ n').x) (C₁ : ∀ n, (Φ₁ n).EndCut) (C₂ : ∀ n, (Φ₂ n).EndCut)
    (hC₁ : ∀ n, tsupport (C₁ n).χ.χ ⊆ (X.𝓕.𝔅.chart (Φ₁ n).x).symm '' closedBall 0 1) (hC₂ : ∀ n, tsupport (C₂ n).χ.χ ⊆ (X.𝓕.𝔅.chart (Φ₂ n).x).symm '' closedBall 0 1) :
    ∃ (T₁ : ∀ n, EndTriple (Φ₁ n) (C₁ n) (mapBundle 𝒜 h).isMatched_free (le_refl 2) 0 (hΦ.pos n).le) (T₂ : ∀ n, EndTriple (Φ₂ n) (C₂ n) (mapBundle 𝒜 h).isMatched_free (le_refl 2) 0 (hΦ.pos n).le),
      ∀ {ψ : ∀ n, ℝ → P (finrank ℝ (V n)) (2 + 0 + 1) (hΦ.pos n).le →L[ℝ] P (finrank ℝ (V n)) (2 + 0 + 1) (hΦ.pos n).le}, (∀ n, SeesEnds (ψ n)) →
        SurfaceEnds (scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => f (kcen X 𝒜 h + v)) 0) (fun n => modL (J := J₀ n) (Mdl.bas (V n)) (2 + 0) (hΦ.pos n).le (hΦ.symm n) (hΦ.smooth n)) ψ
          (fun n => secIncl X 𝒜 h ∘L (T₁ n).pairE (T₂ n)) (fun n => ((mapBundle 𝒜 h).formsFree le_rfl 0 : _ →L[ℝ] _) ∘L (T₁ n).pairF (T₂ n)) (fun n => (T₁ n).pairR (T₂ n) ∘L secRest X 𝒜 h) := by
  obtain ⟨Z, hZ⟩ := hf.exists_scDeriv_sec hs hb hU h0 hUW
  obtain ⟨T, hT⟩ := exists_crOp (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) le_rfl
  obtain ⟨D₀, hD₀⟩ := exists_crOp (mapBundle 𝒜 h).isMatched_free (isZeroOrder_mapTerm 𝒜 h).free le_rfl
  obtain ⟨T₁, T₂, hE⟩ := surfaceEnds_pairs (hB := (mapBundle 𝒜 h).isMatched_free) hΦ hx (isZeroOrder_mapTerm 𝒜 h).free C₁ C₂ hD₀
  have hoff : ∀ n u, OffDiscs ((T₁ n).pairE (T₂ n) u) := fun n u y hy => by
    refine (T₁ n).pairE_off (T₂ n) u (fun h1 => hy _ ?_ (hC₁ n h1)) fun h1 => hy _ ?_ (hC₂ n h1)
    · rw [← EndSystem.free_pts]; exact Or.inl (hΦ.mem₁ n)
    · rw [← EndSystem.free_pts]; exact Or.inl (hΦ.mem₂ n)
  refine ⟨T₁, T₂, fun hψ => (hE hψ).transfer (fun n => ?_) fun n x => secRest_secIncl (hoff n x)⟩
  -- the difference is the sc⁺-operator
  have key : ∀ x : secF 𝒜 h 0, OffDiscs x → scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => f (kcen X 𝒜 h + v)) 0 (secIncl X 𝒜 h x) - (mapBundle 𝒜 h).formsFree le_rfl 0 (D₀ 0 x) =
      Z.toScOperator 0 (sndF 𝒜 h 0 (incF 𝒜 h 0 x)) := fun x hx => by
    have e1 := kerIncl_secIncl hx
    have h1 := hZ hT (kerProj X 𝒜 h 0 (incF 𝒜 h 0 x)) (by rw [e1]; rfl)
    rw [e1] at h1
    have h2 : T 0 (SecSp.sect (incF 𝒜 h 0 x)) = (mapBundle 𝒜 h).formsFree le_rfl 0 (D₀ 0 x) := EndBundle.ev_inj (B := mapBundle 𝒜 h) fun y => by
      rw [hT, formsFree_ev, hD₀, cr_free]
      exact congrArg (fun g => (mapBundle 𝒜 h).cr (mapTerm 𝒜 X.B.a X.B.u) g y) (funext fun z => val_incF x z)
    exact sub_eq_iff_eq_add'.2 (h1.trans (congrArg (· + _) h2))
  have e2 : scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U (fun v => f (kcen X 𝒜 h + v)) 0 ∘L secIncl X 𝒜 h ∘L (T₁ n).pairE (T₂ n) - ((mapBundle 𝒜 h).formsFree le_rfl 0 : _ →L[ℝ] _) ∘L D₀ 0 ∘L (T₁ n).pairE (T₂ n) =
      Z.toScOperator 0 ∘L sndF 𝒜 h 0 ∘L incF 𝒜 h 0 ∘L (T₁ n).pairE (T₂ n) := ContinuousLinearMap.ext fun u => key _ (hoff n u)
  rw [e2]
  exact (((mapBundle 𝒜 h).sp 2 le_rfl).incl_isCompactOperator 0).comp_clm (Z 0 ∘L sndF 𝒜 h 0 ∘L incF 𝒜 h 0 ∘L (T₁ n).pairE (T₂ n))

end SFT.Filler
