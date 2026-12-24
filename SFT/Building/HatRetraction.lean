import SFT.Building.FormEndOps
import SFT.Building.BuildingForms
import SFT.Orbit.FamilyBundle
import SFT.Orbit.StrongImprintingPullback

/-!
# The hat retraction on the forms along a building with several necks

Compare Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.2 and 13; *Polyfold and SFT Notes II*
(arXiv 1808.04939), Section 2.2; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (memoir), Sections 2.4 and 3.

Let `W` be the points with weights of a noded surface, and let `(x_i, y_i)`, `i ∈ I`, be finitely many pairs of points of `W` with equal weights: nodes, or interface
pairs of a building. For gluing parameters `a = (a_i)`, `|a_i| < 1/4`, let `ρ_a` be the map of the space of forms which is `𝑓̂_{a_i} ∘ ⊕̂_{a_i}` on the necks
and the identity elsewhere.

* **`EndSystem.Necks`**, `EndSystem.exists_necks`: discs at the points of the pairs, with disjoint closures.
* **`Necks.hatOp`**: the operator `ρ_a`. **`Necks.res_hatOp`**: on the neck `i` it is `𝑓̂_{a_i} ∘ ⊕̂_{a_i}`; **`Necks.hatOp_off`**: it is the identity off the discs of the necks
  with `a_i ≠ 0`; `Necks.hatOp_zero`.
* **`Necks.isScFam_hatOp`**: a smooth family, `a_i = 0` included, on every level and for the shifted scale; **`Necks.hatOp_idem`**.
* **`Necks.hatOp_eq_iff`**: `ρ_a ξ = ρ_a ξ'` if and only if `⊕̂_{a_i}` takes the same value on `ξ` and `ξ'` on the necks with `a_i ≠ 0`, and `ξ = ξ'` off these necks. So the
  image of `ρ_a` consists of the forms on the glued surface.
* **`isStrongBundleRetraction_family`**: for an sc-smooth retraction `r` and an sc-smooth map `p ↦ a(p)`, the map `(p, ξ) ↦ (r(p), T_{a(r(p))} ξ)` is a strong bundle retraction, for
  every smooth family `T` of projections. **`Necks.isStrongBundleRetraction_hat`**: the case `T = ρ`.
* **`Necks.hatSplit`**, **`Necks.hatBundle`**: the strong bundle over an M-polyfold `O` with an sc-smooth map `a` to the parameters; the fibre over `p` is the image of `ρ_{a(p)}`.
* **`Building.exists_necks`**: for a building all nodal pairs are used, the nodes in the floors and the interface pairs; at an interface pair the point of the lower floor
  comes first.
* `Necks.exists_hatOp_ne`, **`exists_hat_height_two`**: an example of height two, where `ρ_a` is not the identity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

/-! ## 1. Families of projections over a retraction -/

section Family

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {E F : ScBanach} {C : Set (E 0)}

/-- **A smooth family of projections of the fibre, over a retraction of the base**, is a strong bundle retraction. -/
theorem isStrongBundleRetraction_family (r : ScRetraction E C) {D : Set P} (hD : IsOpen D) {T : P → ScOperator F F}
    (hT : ∀ n, IsScFam n P F F D T) (hTT : ∀ p ∈ D, ∀ ξ, T p 0 (T p 0 ξ) = T p 0 ξ) {a : E 0 → P}
    (ha : IsScSmooth (F := ScBanach.const P) r.U a) (haD : MapsTo a r.U D) :
    IsStrongBundleRetraction (E := E) (F := F) r.U fun y => (r y.1, T (a (r y.1)) 0 y.2) := by
  have h1 : ∀ G : ScBanach, IsScSmooth (E := E.prod G) (F := E) (r.U ×ˢ univ) fun y => r y.1 := fun G =>
    IsScSmooth.comp (r.relOpen.prod_univ G).isScDomain r.isScDomain r.isScSmooth ((fstSc E G).isScSmooth (r.relOpen.prod_univ G).isScDomain) fun y hy => hy.1
  have h2 : ∀ G : ScBanach, IsScSmooth (E := E.prod G) (F := ScBanach.const P) (r.U ×ˢ univ) fun y => a (r y.1) := fun G =>
    IsScSmooth.comp (r.relOpen.prod_univ G).isScDomain r.isScDomain ha (h1 G) fun y hy => r.mapsTo hy.1
  have h3 : ∀ G : ScBanach, MapsTo (fun y : E 0 × G 0 => a (r y.1)) (r.U ×ˢ univ) D := fun G y hy => haD (r.mapsTo hy.1)
  refine { mapsTo := fun y hy => ⟨r.mapsTo hy.1, mem_univ _⟩, fst_independent := fun _ _ _ _ => rfl,
           fiber_linear := fun x _ => ⟨map_add (T (a (r x)) 0), map_smul (T (a (r x)) 0)⟩,
           preserves_filtration := ?_, isScSmooth_zero := ?_, isScSmooth_one := ?_, idem := ?_ }
  · rintro m k - x hx ⟨w, rfl⟩ ξ ⟨η, rfl⟩
    exact ⟨r.isScSmooth.isSc1.isSc0.mem_range m w hx, ⟨T _ k η, (T _).toBase_comm k η⟩⟩
  · have hd := (r.relOpen.prod_univ F).isScDomain
    exact (h1 F).scPair hd (isScSmooth_family_comp hd hD hT (h2 F) ((sndSc _ _).isScSmooth hd) (h3 F))
  · have hd := (r.relOpen.prod_univ F.shift).isScDomain
    have h4 := (h1 F.shift).scPair hd (isScSmooth_family_comp hd hD (fun n => (hT n).shift) (h2 F.shift) ((sndSc _ _).isScSmooth hd) (h3 F.shift))
    refine IsScSmooth.congr hd (fun y _ => ?_) h4
    refine Prod.ext rfl ?_
    change T (a (r y.1)) 1 y.2 = Function.invFun (F.toBase 1) (T (a (r y.1)) 0 (F.toBase 1 y.2))
    rw [← (T (a (r y.1))).toBase_comm]
    exact (Function.leftInverse_invFun (F.toBase_injective 1) _).symm
  · rintro ⟨x, ξ⟩ ⟨hx, -⟩
    refine Prod.ext (r.idem x hx) ?_
    change T (a (r (r x))) 0 (T (a (r x)) 0 ξ) = T (a (r x)) 0 ξ
    rw [r.idem x hx, hTT _ (haD (r.mapsTo hx))]

/-- **The splitting through the images** of a smooth family of projections. -/
def rangeSplit {D : Set P} (hD : IsOpen D) {T : P → ScOperator F F} (hT : ∀ n, IsScFam n P F F D T)
    (hTT : ∀ p ∈ D, ∀ ξ, T p 0 (T p 0 ξ) = T p 0 ξ) : FamSplit (fun p : D => LinearMap.range (T p 0 : F 0 →ₗ[ℝ] F 0)) T where
  plus p := (T p 0 : F 0 →ₗ[ℝ] F 0).rangeRestrict
  co p := (LinearMap.range (T p 0 : F 0 →ₗ[ℝ] F 0)).subtype
  plus_co p ζ := by
    obtain ⟨_, ξ, rfl⟩ := ζ
    exact Subtype.ext (hTT p p.2 ξ)
  co_plus p ξ := rfl
  isOpen := hD
  smooth := hT

end Family

/-! ## 2. Pairs of ends with discs -/

namespace EndSystem

variable {X : NodedSurface}

/-- **Necks**: pairs of points `x_i = pt (i, true)`, `y_i = pt (i, false)` of `W` with equal weights, and discs at these points with disjoint closures. On the neck
`i` the coordinates are `s ≥ 0` at `x_i` and `s' ≤ 0` at `y_i`. -/
structure Necks (W : EndSystem X) (I : Type) where
  pt : I × Bool → X.S
  φ : I × Bool → OpenPartialHomeomorph X.S ℂ
  mem : ∀ q, pt q ∈ W.pts
  disk : ∀ q, W.IsDisk (φ q) (pt q)
  weight : ∀ i m, W.w m (pt (i, false)) = W.w m (pt (i, true))
  disj : ∀ q q', q ≠ q' → Disjoint ((φ q).symm '' closedBall 0 1) ((φ q').symm '' closedBall 0 1)

/-- **Necks exist** for all pairs of points with equal weights, if the points are different; the discs can be taken in given neighbourhoods. -/
theorem exists_necks (W : EndSystem X) {I : Type} {pt : I × Bool → X.S} (hpt : Injective pt) (hm : ∀ q, pt q ∈ W.pts)
    (hw : ∀ i m, W.w m (pt (i, false)) = W.w m (pt (i, true))) {U : X.S → Set X.S} (hU : ∀ q, U (pt q) ∈ 𝓝 (pt q)) :
    ∃ N : W.Necks I, N.pt = pt ∧ ∀ q, (N.φ q).source ⊆ U (pt q) := by
  obtain ⟨φ, h1, h2⟩ := W.exists_disks (N := range pt) (W.finite_pts.subset (range_subset_iff.2 hm)) (U := U) (by rintro _ ⟨q, rfl⟩; exact hU q)
  exact ⟨⟨pt, fun q => φ (pt q), hm, fun q => (h1 _ ⟨q, rfl⟩).1, hw, fun q q' h => h2 _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ (hpt.ne h)⟩, rfl, fun q => (h1 _ ⟨q, rfl⟩).2⟩

/-- **The set of the gluing parameters** `|a_i| < 1/4`. -/
def polydisc (I : Type) : Set (I → ℂ) := {a | ∀ i, ‖a i‖ < 1 / 4}

lemma isOpen_polydisc (I : Type) [Finite I] : IsOpen (polydisc I) := by
  have h : polydisc I = ⋂ i, {a : I → ℂ | ‖a i‖ < 1 / 4} := by ext a; simp [polydisc]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).norm continuous_const

/-- The parameter `0`. -/
def zeroP (I : Type) : polydisc I := ⟨0, fun i => by simp⟩

namespace Necks

variable {W : EndSystem X} {I : Type} (N : W.Necks I)

/-- The closed disc at a point. -/
def disc (q : I × Bool) : Set X.S := (N.φ q).symm '' closedBall 0 1

/-- The union of the discs of the necks with `a_i ≠ 0`. -/
def active (a : I → ℂ) : Set X.S := ⋃ (i : I) (_ : a i ≠ 0), N.disc (i, true) ∪ N.disc (i, false)

/-- The weights of the neck `i`. -/
abbrev wt (i : I) (m : ℕ) : ℝ := W.w m (N.pt (i, true))

lemma wt_nonneg (i : I) : 0 ≤ N.wt i 0 := (W.pos _).le

lemma wt_mono (i : I) : StrictMono (N.wt i) := W.mono _

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (B : W.EndBundle F) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
  {ι : Type} [Fintype ι] (e : F ≃L[ℝ] (ι → ℝ))

lemma two_le_add (hℓ : 2 ≤ ℓ) (m : ℕ) : 2 ≤ ℓ + m := hℓ.trans (Nat.le_add_right _ _)

variable (ℓ ι) in
/-- The pairs of functions on the two half-cylinders of the neck `i`, of class `(ℓ + m, w_m)`. -/
abbrev G (i : I) : ScBanach := pairSc ℓ (N.wt i) (N.wt_nonneg i) (N.wt_mono i) ι

/-- The operators of the end `x_i`. -/
def opsP (i : I) : FormOps B hℓ (N.φ (i, true)) (N.pt (i, true)) neckCut isSide_pos (Orbit.modP ℓ (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) (two_le_add hℓ) e :=
  (exists_formOps B (N.disk _) (N.mem _) (isCut_neckCut (N.mem _)) isSide_pos (two_le_add hℓ) e hℓ (fun _ => rfl) fun _ => rfl).some

/-- The operators of the end `y_i`. -/
def opsN (i : I) : FormOps B hℓ (N.φ (i, false)) (N.pt (i, false)) neckCut isSide_neg (Orbit.modN ℓ (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) (two_le_add hℓ) e :=
  (exists_formOps B (N.disk _) (N.mem _) (isCut_neckCut (N.mem _)) isSide_neg (two_le_add hℓ) e hℓ (fun _ => rfl) fun m => (N.weight i m).symm).some

/-- **The restriction of a form to the neck `i`**: the values on `∂_s` on the two half-cylinders, in linear coordinates of `F`. -/
def res (i : I) : ScOperator (B.sp ℓ hℓ) (N.G ℓ ι i) := pairOp (N.opsP B hℓ e i).ρ (N.opsN B hℓ e i).ρ

/-- The extension by zero, with cut-offs. -/
def ext (i : I) : ScOperator (N.G ℓ ι i) (B.sp ℓ hℓ) := (N.opsP B hℓ e i).η.comp (fstSc _ _) + (N.opsN B hℓ e i).η.comp (sndSc _ _)

lemma res_apply (i : I) (m : ℕ) (ξ : (B.sp ℓ hℓ) m) : N.res B hℓ e i m ξ = ((N.opsP B hℓ e i).ρ m ξ, (N.opsN B hℓ e i).ρ m ξ) := rfl

lemma ext_apply (i : I) (m : ℕ) (g : (N.G ℓ ι i) m) : N.ext B hℓ e i m g = (N.opsP B hℓ e i).η m g.1 + (N.opsN B hℓ e i).η m g.2 := rfl

/-- The pairs on which `ρ ∘ η` is the identity. -/
def fixS (i : I) : Set ((N.G ℓ ι i) 0) := {g | g.1 ∈ (N.opsP B hℓ e i).fixSet ∧ g.2 ∈ (N.opsN B hℓ e i).fixSet}

section Trivial

variable {B} (hP : ∀ y ∉ W.pts, ∀ v, B.P y v = v)

include hP in
lemma res_ext {i : I} {g : (N.G ℓ ι i) 0} (hg : g ∈ N.fixS B hℓ e i) : N.res B hℓ e i 0 (N.ext B hℓ e i 0 g) = g := by
  have hd : ∀ i, Disjoint (N.disc (i, true)) (N.disc (i, false)) := fun i => N.disj _ _ (by simp)
  rw [ext_apply, map_add, res_apply, res_apply, (N.opsP B hℓ e i).rho_eta_fix (N.disk _) hP hg.1, (N.opsN B hℓ e i).rho_eta_fix (N.disk _) hP hg.2,
    (N.opsP B hℓ e i).rho_eta_disjoint (N.opsN B hℓ e i) (hd i), (N.opsN B hℓ e i).rho_eta_disjoint (N.opsP B hℓ e i) (hd i).symm]
  exact Prod.ext (add_zero _) (zero_add _)

lemma res_ext_ne {i j : I} (hij : i ≠ j) (g : (N.G ℓ ι i) 0) : N.res B hℓ e j 0 (N.ext B hℓ e i 0 g) = 0 := by
  have hd : ∀ b b', Disjoint (N.disc (i, b)) (N.disc (j, b')) := fun b b' => N.disj _ _ fun h => hij (congrArg Prod.fst h)
  rw [ext_apply, map_add, res_apply, res_apply, (N.opsP B hℓ e i).rho_eta_disjoint (N.opsP B hℓ e j) (hd _ _),
    (N.opsN B hℓ e i).rho_eta_disjoint (N.opsN B hℓ e j) (hd _ _), (N.opsP B hℓ e i).rho_eta_disjoint (N.opsN B hℓ e j) (hd _ _),
    (N.opsN B hℓ e i).rho_eta_disjoint (N.opsP B hℓ e j) (hd _ _)]
  exact Prod.ext (add_zero _) (add_zero _)

end Trivial

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- `𝑓̂_a(⊕̂_a g) - g` vanishes near the boundary of the neck. -/
lemma gluCut_sub_mem {i : I} {a : ℂ} (ha : ‖a‖ < 1 / 4) (g : (N.G ℓ ι i) 0) : gluCut ℓ _ _ _ hβ ι a 0 g - g ∈ N.fixS B hℓ e i := by
  have hk : 2 ≤ ℓ + 0 := hℓ
  have h1 : ∀ s : ℝ, 1 ≤ s → ∀ t : ℝ, neckCut (expPolar (s, t)) = 1 := fun s hs t => by
    rw [neckCut_expPolar]; exact Real.smoothTransition.one_of_one_le hs
  constructor
  · intro j s t
    have e0 : fnC (Ici 0) (Orbit.modP ℓ (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) hk ((gluCut ℓ _ _ _ hβ ι a 0 g - g).1 j) (s, (t : S1)) =
        fnC (Ici 0) (Orbit.modP ℓ (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) hk ((gluCut ℓ _ _ _ hβ ι a 0 g).1 j) (s, (t : S1)) -
          fnC (Ici 0) (Orbit.modP ℓ (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) hk (g.1 j) (s, (t : S1)) :=
      map_sub (fnL (M := Orbit.modP ℓ (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) (two_le_add hℓ) halfPos (s, (t : S1))) _ _
    by_cases hs : s.1 ≤ 2
    · have h2 := fnC_gluCut_fst (h0 := N.wt_nonneg i) (hmono := N.wt_mono i) hβ ha hk g j (s, (t : S1)) hs
      have h3 := e0.trans (sub_eq_zero.2 h2)
      exact (congrArg (_ * ·) h3).trans ((mul_zero _).trans h3.symm)
    · rw [h1 _ (by linarith [not_le.1 hs]), one_mul]
  · intro j s t
    have e0 : fnC (Iic 0) (Orbit.modN ℓ (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) hk ((gluCut ℓ _ _ _ hβ ι a 0 g - g).2 j) (s, (t : S1)) =
        fnC (Iic 0) (Orbit.modN ℓ (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) hk ((gluCut ℓ _ _ _ hβ ι a 0 g).2 j) (s, (t : S1)) -
          fnC (Iic 0) (Orbit.modN ℓ (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) hk (g.2 j) (s, (t : S1)) :=
      map_sub (fnL (M := Orbit.modN ℓ (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) (two_le_add hℓ) halfNeg (s, (t : S1))) _ _
    by_cases hs : -2 ≤ s.1
    · have h2 := fnC_gluCut_snd (h0 := N.wt_nonneg i) (hmono := N.wt_mono i) hβ ha hk g j (s, (t : S1)) hs
      have h3 := e0.trans (sub_eq_zero.2 h2)
      exact (congrArg (_ * ·) h3).trans ((mul_zero _).trans h3.symm)
    · rw [h1 _ (by linarith [not_le.1 hs]), one_mul]

/-! ## 3. The hat retraction -/

variable [Fintype I]

/-- **The operator `ρ_a`**: `𝑓̂_{a_i} ∘ ⊕̂_{a_i}` on the neck `i`, the identity elsewhere. -/
def hatOp (a : I → ℂ) : ScOperator (B.sp ℓ hℓ) (B.sp ℓ hℓ) :=
  ScOperator.id _ + sumOp Finset.univ fun i => (N.ext B hℓ e i).comp
    ((gluCut ℓ _ _ _ hβ ι (a i) + smulSc (-1) (ScOperator.id (N.G ℓ ι i))).comp (N.res B hℓ e i))

lemma hatOp_apply (a : I → ℂ) (m : ℕ) (ξ : (B.sp ℓ hℓ) m) : N.hatOp B hℓ e hβ a m ξ =
    ξ + ∑ i, N.ext B hℓ e i m (gluCut ℓ _ _ _ hβ ι (a i) m (N.res B hℓ e i m ξ) - N.res B hℓ e i m ξ) := by
  rw [hatOp, ScOperator.add_apply, sumOp_apply]
  refine congrArg (ξ + ·) (Finset.sum_congr rfl fun i _ => congrArg (N.ext B hℓ e i m) ?_)
  change gluCut ℓ _ _ _ hβ ι (a i) m _ + (-1 : ℝ) • N.res B hℓ e i m ξ = _
  rw [neg_one_smul, ← sub_eq_add_neg]
  rfl

lemma hatOp_eq_locMap (a : I → ℂ) (ξ : (B.sp ℓ hℓ) 0) :
    N.hatOp B hℓ e hβ a 0 ξ = locMap (N.res B hℓ e) (N.ext B hℓ e) (fun i => gluCut ℓ _ _ _ hβ ι (a i) 0) ξ := N.hatOp_apply B hℓ e hβ a 0 ξ

/-- **`a ↦ ρ_a` is a smooth family**, `a_i = 0` included. -/
theorem isScFam_hatOp (n : ℕ) : IsScFam n (I → ℂ) (B.sp ℓ hℓ) (B.sp ℓ hℓ) (polydisc I) (N.hatOp B hℓ e hβ) := by
  refine (isScFam_const n _ _).add (isScFam_sum _ fun i _ => IsScFam.sandwich ?_ _ _)
  refine IsScFam.add ?_ (isScFam_const n _ _)
  exact (isScFam_gluCut hβ n).comp_clm (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℂ) i) fun a ha =>
    mem_ball_zero_iff.2 ((ha i).trans_le (quarter_le_stepRad (by norm_num)))

/-- At `a = 0` it is the identity. -/
theorem hatOp_zero (m : ℕ) (ξ : (B.sp ℓ hℓ) m) : N.hatOp B hℓ e hβ 0 m ξ = ξ := by
  rw [hatOp_apply, Finset.sum_eq_zero, add_zero]
  intro i _
  rw [show (0 : I → ℂ) i = 0 from rfl, gluCut_zero, sub_self, map_zero]

/-- **Off the discs of the necks with `a_i ≠ 0`, `ρ_a` is the identity.** -/
theorem hatOp_off (a : I → ℂ) (m : ℕ) (ξ : (B.sp ℓ hℓ) m) {y : X.S} (hy : y ∉ N.active a) :
    B.ev hℓ m y (N.hatOp B hℓ e hβ a m ξ) = B.ev hℓ m y ξ := by
  rw [hatOp_apply, map_add, map_sum, Finset.sum_eq_zero, add_zero]
  intro i _
  by_cases hi : a i = 0
  · rw [hi, gluCut_zero, sub_self, map_zero, map_zero]
  · have h1 : ∀ b, y ∉ N.disc (i, b) := fun b hb => hy (mem_iUnion₂.2 ⟨i, hi, by cases b; exacts [Or.inr hb, Or.inl hb]⟩)
    rw [ext_apply, map_add, (N.opsP B hℓ e i).eta_off m _ (h1 true), (N.opsN B hℓ e i).eta_off m _ (h1 false), add_zero]

section Trivial

variable {B} (hP : ∀ y ∉ W.pts, ∀ v, B.P y v = v) {a : I → ℂ} (ha : a ∈ polydisc I)
include hP ha

/-- **On the neck `i` the operator `ρ_a` is `𝑓̂_{a_i} ∘ ⊕̂_{a_i}`.** -/
theorem res_hatOp (m : ℕ) (ξ : (B.sp ℓ hℓ) m) (i : I) :
    N.res B hℓ e i m (N.hatOp B hℓ e hβ a m ξ) = gluCut ℓ _ _ _ hβ ι (a i) m (N.res B hℓ e i m ξ) := by
  refine (N.G ℓ ι i).toBase_injective m ?_
  rw [(N.res B hℓ e i).toBase_comm, (N.hatOp B hℓ e hβ a).toBase_comm, (gluCut ℓ _ _ _ hβ ι (a i)).toBase_comm, (N.res B hℓ e i).toBase_comm,
    hatOp_eq_locMap]
  exact rho_locMap (V := fun i => N.fixS B hℓ e i) (fun i g hg => N.res_ext hℓ e hP hg) (fun i j hij g _ => N.res_ext_ne hℓ e hij g)
    (fun i => N.gluCut_sub_mem B hℓ e hβ (ha i) _) i

/-- **`ρ_a ∘ ρ_a = ρ_a`**, on every level. -/
theorem hatOp_idem (m : ℕ) (ξ : (B.sp ℓ hℓ) m) : N.hatOp B hℓ e hβ a m (N.hatOp B hℓ e hβ a m ξ) = N.hatOp B hℓ e hβ a m ξ := by
  conv_lhs => rw [hatOp_apply]
  simp only [N.res_hatOp hℓ e hβ hP ha]
  rw [Finset.sum_eq_zero, add_zero]
  intro i _
  rw [gluCut_idem hβ ((ha i).trans_le (quarter_le_stepRad (by norm_num))), sub_self, map_zero]

/-- The form `ξ` lies in the image of `ρ_a` if and only if its restrictions to the necks lie in the images of `𝑓̂_{a_i}`. -/
theorem hatOp_eq_self_iff (m : ℕ) (ξ : (B.sp ℓ hℓ) m) :
    N.hatOp B hℓ e hβ a m ξ = ξ ↔ ∀ i, gluCut ℓ _ _ _ hβ ι (a i) m (N.res B hℓ e i m ξ) = N.res B hℓ e i m ξ := by
  constructor
  · intro h i
    rw [← N.res_hatOp hℓ e hβ hP ha, h]
  · intro h
    rw [hatOp_apply]
    simp only [h, sub_self, map_zero, Finset.sum_const_zero, add_zero]

/-- **The image of `ρ_a` and the forms on the glued surface**: `ρ_a ξ = ρ_a ξ'` if and only if the hat gluings `⊕̂_{a_i}` of `ξ` and `ξ'` on the finite cylinders `Z_{a_i}` are equal for all
`i` with `a_i ≠ 0`, and `ξ = ξ'` off these necks. -/
theorem hatOp_eq_iff (m : ℕ) (ξ ξ' : (B.sp ℓ hℓ) m) : N.hatOp B hℓ e hβ a m ξ = N.hatOp B hℓ e hβ a m ξ' ↔
    (∀ i, a i ≠ 0 → finPlus ℓ _ _ _ hβ ι (a i) m (N.res B hℓ e i m ξ) = finPlus ℓ _ _ _ hβ ι (a i) m (N.res B hℓ e i m ξ')) ∧
      ∀ y ∉ N.active a, B.ev hℓ m y ξ = B.ev hℓ m y ξ' := by
  have hr : ∀ i, ‖a i‖ < stepRad 3 := fun i => (ha i).trans_le (quarter_le_stepRad (by norm_num))
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun y hy => ?_⟩
    · have h1 := congrArg (N.res B hℓ e i m) h
      rw [N.res_hatOp hℓ e hβ hP ha, N.res_hatOp hℓ e hβ hP ha, ← finCo_finPlus hβ hi (hr i), ← finCo_finPlus hβ hi (hr i)] at h1
      have h2 := congrArg (finPlus ℓ _ _ _ hβ ι (a i) m) h1
      rwa [finPlus_finCo hβ hi (hr i), finPlus_finCo hβ hi (hr i)] at h2
    · rw [← N.hatOp_off B hℓ e hβ a m ξ hy, h, N.hatOp_off B hℓ e hβ a m ξ' hy]
  · rintro ⟨h1, h2⟩
    refine B.ev_inj fun y => ?_
    by_cases hy : y ∈ N.active a
    · obtain ⟨i, hi, hy⟩ := mem_iUnion₂.1 hy
      have h3 : N.res B hℓ e i m (N.hatOp B hℓ e hβ a m ξ) = N.res B hℓ e i m (N.hatOp B hℓ e hβ a m ξ') := by
        rw [N.res_hatOp hℓ e hβ hP ha, N.res_hatOp hℓ e hβ hP ha, ← finCo_finPlus hβ hi (hr i), ← finCo_finPlus hβ hi (hr i), h1 i hi]
      rcases hy with hy | hy
      · exact (N.opsP B hℓ e i).ev_eq_of_rho (N.disk _) (N.mem _) (congrArg Prod.fst h3) hy
      · exact (N.opsN B hℓ e i).ev_eq_of_rho (N.disk _) (N.mem _) (congrArg Prod.snd h3) hy
    · rw [N.hatOp_off B hℓ e hβ a m ξ hy, N.hatOp_off B hℓ e hβ a m ξ' hy, h2 y hy]

omit ha in
/-- **The hat retraction is a strong bundle retraction**: for an sc-smooth retraction `r` of the base, and gluing parameters `a(p)` which depend sc-smoothly on `p`, `a_i = 0` included,
`(p, ξ) ↦ (r(p), ρ_{a(r(p))} ξ)`. With `r = Id` it is a strong bundle retraction over the identity. -/
theorem isStrongBundleRetraction_hat {E : ScBanach} {C : Set (E 0)} (r : ScRetraction E C) {a : E 0 → I → ℂ}
    (hs : IsScSmooth (F := ScBanach.const (I → ℂ)) r.U a) (haD : MapsTo a r.U (polydisc I)) :
    IsStrongBundleRetraction (E := E) (F := B.sp ℓ hℓ) r.U fun y => (r y.1, N.hatOp B hℓ e hβ (a (r y.1)) 0 y.2) :=
  isStrongBundleRetraction_family r (isOpen_polydisc I) (N.isScFam_hatOp B hℓ e hβ) (fun _ hp ξ => N.hatOp_idem hℓ e hβ hP hp 0 ξ) hs haD

omit ha in
/-- **For `a_i ≠ 0` the operator `ρ_a` is not the identity.** -/
theorem exists_hatOp_ne [Nonempty ι] (ha : a ∈ polydisc I) {i : I} (hi : a i ≠ 0) : ∃ ξ : (B.sp ℓ hℓ) 0, N.hatOp B hℓ e hβ a 0 ξ ≠ ξ := by
  obtain ⟨j⟩ := (inferInstance : Nonempty ι)
  have hk : 2 ≤ ℓ + 0 := hℓ
  set s₀ : ℝ := glLength (a i) / 2 + 3 with hs₀
  have hR : 3 < glLength (a i) / 2 := Orbit.three_lt_glLength hi (ha i)
  let b : ContDiffBump s₀ := ⟨1, 2, one_pos, one_lt_two⟩
  have hφ : IsTest fun p : ℝ × ℝ => b p.1 := by
    refine ⟨b.contDiff.comp contDiff_fst, fun _ _ => rfl, |s₀| + 2, fun s _ hs => b.zero_of_le_dist ?_⟩
    rw [Real.dist_eq]
    change 2 ≤ |s - s₀|
    linarith [abs_sub_abs_le_abs_sub s s₀]
  let w := toH (ℓ + 0) (Neck.δ_nonneg (N.wt i) (N.wt_nonneg i) (N.wt_mono i) 0) hφ
  let g : (N.G ℓ ι i) 0 := (fun _ => qPo ℓ (N.wt i) (N.wt_nonneg i) (N.wt_mono i) 0 w, 0)
  let p : Ici (0 : ℝ) := ⟨s₀, by change (0 : ℝ) ≤ s₀; linarith⟩
  refine ⟨N.ext B hℓ e i 0 g, fun h => ?_⟩
  have h1 := (N.hatOp_eq_self_iff hℓ e hβ hP ha 0 _).1 h i
  have h2 := fnC_gluCut_fst_zero (h0 := N.wt_nonneg i) (hmono := N.wt_mono i) hβ hi (ha i) hk (N.res B hℓ e i 0 (N.ext B hℓ e i 0 g)) j (p, ((0 : ℝ) : S1)) le_rfl
  rw [h1, ext_apply, map_add, res_apply, res_apply, (N.opsN B hℓ e i).rho_eta_disjoint (N.opsP B hℓ e i) (N.disj _ _ (by simp))] at h2
  have h3 := (N.opsP B hℓ e i).rho_eta (N.disk _) hP 0 g.1 j p 0
  have h4 : fnC (Ici 0) (Orbit.modP ℓ (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) hk (g.1 j) (p, ((0 : ℝ) : S1)) = 1 := by
    refine (fnC_modP_mk 0 hk w _).trans ((repC_toH hk hφ s₀ 0).trans ?_)
    exact b.one_of_mem_closedBall (mem_closedBall_self one_pos.le)
  have h5 : neckCut (expPolar (1 * (p : ℝ), 1 * 0)) = 1 := by
    rw [neckCut_expPolar]; exact Real.smoothTransition.one_of_one_le (by change 1 ≤ 1 * s₀; linarith)
  rw [h5, one_mul] at h3
  have h6 := (congrArg (fun u => fnC (Ici 0) (Orbit.modP ℓ (N.wt i) (N.wt_nonneg i) (N.wt_mono i)) hk u (p, ((0 : ℝ) : S1)))
    (congrFun (add_zero ((N.opsP B hℓ e i).ρ 0 ((N.opsP B hℓ e i).η 0 g.1))) j)).symm.trans h2
  exact one_ne_zero (h4.symm.trans (h3.symm.trans h6))

end Trivial

/-! ## 4. The strong bundle -/

section Bundle

variable {B} (hP : ∀ y ∉ W.pts, ∀ v, B.P y v = v)

/-- The family `ρ_a` with its splitting through the images. -/
def hatSplit : FamSplit (fun a : polydisc I => LinearMap.range (N.hatOp B hℓ e hβ a 0 : (B.sp ℓ hℓ) 0 →ₗ[ℝ] (B.sp ℓ hℓ) 0)) (N.hatOp B hℓ e hβ) :=
  rangeSplit (isOpen_polydisc I) (N.isScFam_hatOp B hℓ e hβ) fun _ ha ξ => N.hatOp_idem hℓ e hβ hP ha 0 ξ

/-- The gluing parameters as an M-polyfold. -/
abbrev parPolyfold (I : Type) [Fintype I] : MPolyfold (polydisc I) := openBase (isOpen_polydisc I) (zeroP I)

/-- **The strong bundle of the images of `ρ_a`** over the gluing parameters. -/
def parBundle : StrongBundle (parPolyfold I) (N.hatSplit hℓ e hβ hP).proj := (N.hatSplit hℓ e hβ hP).bundle (zeroP I)

variable {O : Type*} [TopologicalSpace O] [T2Space O] [ParacompactSpace O] [TopologicalSpace.MetrizableSpace O] {PO : MPolyfold O}

instance (a : O → polydisc I) : ParacompactSpace (pullbackSpace (N.hatSplit hℓ e hβ hP).proj a) := paracompactSpace_of_metrizableSpace _

/-- **The strong bundle over `O`** with the fibre `ρ_{a(p)}(F₀)` over `p`, for an sc-smooth map `a` to the gluing parameters. -/
def hatBundle {a : O → polydisc I} (ha : PO.IsScSmoothMap (parPolyfold I) a) :
    StrongBundle PO (pullbackProj (N.hatSplit hℓ e hβ hP).proj a) := (N.parBundle hℓ e hβ hP).pullback ha

end Bundle

end Necks

end EndSystem

/-! ## 5. Buildings -/

namespace Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {d : WeightSequence J} (α : Building H 3 (d.δ 0).δ)

instance : Fintype α.dom.nodes := α.dom.finite_nodes.fintype

/-- **The necks of a building**: all its nodal pairs. The weights at the two points are equal; at an interface pair `(z, z')`, `z` in the lower floor, the first point is
`z`. -/
theorem exists_necks {U : α.dom.S → Set α.dom.S} (hU : ∀ x, U x ∈ 𝓝 x) : ∃ N : (α.ends d).Necks α.dom.nodes,
    (∀ p, p.1 = s(N.pt (p, true), N.pt (p, false))) ∧ (∀ p z z', α.data.IsIface z z' → p.1 = s(z, z') → N.pt (p, true) = z ∧ N.pt (p, false) = z') ∧
      ∀ q, (N.φ q).source ⊆ U (N.pt q) := by
  have h1 : ∀ p : α.dom.nodes, ∃ z : α.dom.S × α.dom.S, p.1 = s(z.1, z.2) ∧ (α.data.IsIface z.1 z.2 ∨ α.data.floor z.1 = α.data.floor z.2) := by
    rintro ⟨p, hp⟩
    induction p using Sym2.ind with
    | _ x y =>
      rcases α.isBuilding.floor_node x y hp with h | h | h
      · exact ⟨(x, y), rfl, Or.inr h⟩
      · exact ⟨(x, y), rfl, Or.inl h⟩
      · exact ⟨(y, x), Sym2.eq_swap, Or.inl h⟩
  choose z hz hz' using h1
  let pt : α.dom.nodes × Bool → α.dom.S := fun q => if q.2 then (z q.1).1 else (z q.1).2
  have hmem : ∀ q, pt q ∈ q.1.1 := by
    rintro ⟨p, b⟩
    have h2 := hz p
    cases b
    · exact h2 ▸ Sym2.mem_mk_right _ _
    · exact h2 ▸ Sym2.mem_mk_left _ _
  have hne : ∀ p, (z p).1 ≠ (z p).2 := fun p h => α.dom.not_diag p.1 p.2 (by rw [hz p]; exact Sym2.mk_isDiag_iff.2 h)
  have hinj : Injective pt := by
    rintro ⟨p, b⟩ ⟨p', b'⟩ h
    obtain rfl : p = p' := Subtype.ext (α.dom.disjoint p.1 p.2 p'.1 p'.2 _ (hmem (p, b)) (h ▸ hmem (p', b')))
    cases b <;> cases b'
    · rfl
    · exact absurd h.symm (hne p)
    · exact absurd h (hne p)
    · rfl
  have horb : ∀ p, α.data.orbit (z p).2 = α.data.orbit (z p).1 := fun p => by
    rcases hz' p with h | h
    · exact (α.isBuilding.orbit_iface _ _ h).symm
    · have hn : s((z p).1, (z p).2) ∈ α.dom.nodes := hz p ▸ p.2
      have h3 : (z p).1 ∈ α.data.punct ↔ (z p).2 ∈ α.data.punct :=
        ⟨fun h4 => by_contra fun h5 => α.isBuilding.partner_notMem (Sym2.eq_swap ▸ hn) h5 h4, fun h4 => by_contra fun h5 => α.isBuilding.partner_notMem hn h5 h4⟩
      have h6 : (z p).1 ∉ α.data.punct := by
        rintro ((h4 | ⟨w, h4⟩) | (h4 | ⟨w, h4⟩))
        · exact Set.disjoint_left.1 α.isBuilding.free_nodal (Or.inr h4) ⟨_, hn, Sym2.mem_mk_left _ _⟩
        · have h7 := α.dom.disjoint _ hn _ h4.1 _ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
          have h8 : (z p).2 = w := Sym2.congr_right.1 h7
          have := h4.2
          rw [← h8] at this; omega
        · exact Set.disjoint_left.1 α.isBuilding.free_nodal (Or.inl (Or.inl h4)) ⟨_, hn, Sym2.mem_mk_left _ _⟩
        · have h7 := α.dom.disjoint _ hn _ h4.1 _ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
          have h8 : (z p).2 = w := Sym2.congr_right.1 (h7.trans Sym2.eq_swap)
          have := h4.2
          rw [← h8] at this; omega
      rw [(α.isBuilding.orbit_none _).2 h6, (α.isBuilding.orbit_none _).2 fun h => h6 (h3.2 h)]
  obtain ⟨N, h2, h3⟩ := (α.ends d).exists_necks hinj (fun q => (α.mem_pts_ends).2 (Or.inr ⟨_, q.1.2, hmem q⟩))
    (fun p m => by
      change (d.δ m).δ (α.data.orbit (z p).2) = (d.δ m).δ (α.data.orbit (z p).1)
      rw [horb]) fun q => hU (pt q)
  refine ⟨N, fun p => by rw [h2]; exact hz p, fun p w w' hw hp => ?_, fun q => by rw [h2]; exact h3 q⟩
  rw [h2]
  change (z p).1 = w ∧ (z p).2 = w'
  have h4 := (hz p).symm.trans hp
  rcases Sym2.eq_iff.1 h4 with h5 | h5
  · exact h5
  · exfalso
    have h6 := hw.2
    rcases hz' p with h | h
    · have h7 := h.2
      rw [h5.1, h5.2] at h7; omega
    · rw [h5.1, h5.2] at h; omega

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {β : ℝ → ℝ} (hβ : IsCutoff β) {ι : Type} [Fintype ι] (e : Cx V ≃L[ℝ] (ι → ℝ))

/-- **The hat retraction on the fixed space of forms of a building**: the family `ρ_a`, for gluing parameters at all nodes and interface pairs. -/
def hatOp (N : (α.ends d).Necks α.dom.nodes) (a : α.dom.nodes → ℂ) : ScOperator (α.formSp d V) (α.formSp d V) :=
  N.hatOp ((α.ends d).cxBundle V) le_rfl e hβ a

/-- **It is a strong bundle retraction** over every retraction of a base with sc-smooth gluing parameters. -/
theorem isStrongBundleRetraction_hat (N : (α.ends d).Necks α.dom.nodes) {Z : ScBanach} {C : Set (Z 0)} (r : ScRetraction Z C) {a : Z 0 → α.dom.nodes → ℂ}
    (hs : IsScSmooth (F := ScBanach.const (α.dom.nodes → ℂ)) r.U a) (haD : MapsTo a r.U (EndSystem.polydisc α.dom.nodes)) :
    IsStrongBundleRetraction (E := Z) (F := α.formSp d V) r.U fun y => (r y.1, α.hatOp V hβ e N (a (r y.1)) 0 y.2) :=
  N.isStrongBundleRetraction_hat le_rfl e hβ (fun _ _ _ => rfl) r hs haD

end Building

/-! ## 6. An example -/

open Ellipsoid in
/-- **An example**: the building of height two of `exists_forms_height_two`, with necks at its nodal pairs. The base is the space of gluing parameters itself; `ρ_a` is a strong
bundle retraction over the polydisc, the identity for `a = 0`, and not the identity if the parameter `a_p` of the interface pair is not `0`. -/
theorem exists_hat_height_two {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (d : WeightSequence (ellCJ hb)) (α : Building (ellSH hb) 3 (d.δ 0).δ) (z z' : α.dom.S) (p : α.dom.nodes) (N : (α.ends d).Necks α.dom.nodes)
      (r : ScRetraction (ScBanach.const (α.dom.nodes → ℂ)) univ) (e : Cx R3 ≃L[ℝ] (Fin (Module.finrank ℝ (Cx R3)) → ℝ)),
      α.data.top = 1 ∧ α.data.IsIface z z' ∧ p.1 = s(z, z') ∧ N.pt (p, true) = z ∧ N.pt (p, false) = z' ∧
        r.U = EndSystem.polydisc α.dom.nodes ∧ (∀ a, r a = a) ∧
        IsStrongBundleRetraction (E := ScBanach.const (α.dom.nodes → ℂ)) (F := α.formSp d R3) r.U (fun y => (r y.1, α.hatOp R3 hβ e N (r y.1) 0 y.2)) ∧
        (∀ ξ, α.hatOp R3 hβ e N 0 0 ξ = ξ) ∧ ∀ a ∈ EndSystem.polydisc α.dom.nodes, a p ≠ 0 → ∃ ξ, α.hatOp R3 hβ e N a 0 ξ ≠ ξ := by
  obtain ⟨d, α, P, z, z', h1, h2, -⟩ := exists_forms_height_two hb hirr
  obtain ⟨N, -, h3, -⟩ := α.exists_necks (d := d) (U := fun _ => univ) fun _ => univ_mem
  let p : α.dom.nodes := ⟨s(z, z'), h2.1⟩
  let r : ScRetraction (ScBanach.const (α.dom.nodes → ℂ)) univ :=
    { U := EndSystem.polydisc α.dom.nodes
      toFun := id
      relOpen := relOpen_const (EndSystem.isOpen_polydisc _)
      mapsTo := mapsTo_id _
      isScSmooth := (ScOperator.id _).isScSmooth (relOpen_const (EndSystem.isOpen_polydisc _)).isScDomain
      idem := fun _ _ => rfl }
  let e : Cx R3 ≃L[ℝ] (Fin (Module.finrank ℝ (Cx R3)) → ℝ) := (Module.finBasis ℝ (Cx R3)).equivFun.toContinuousLinearEquiv
  have hne : Nonempty (Fin (Module.finrank ℝ (Cx R3))) := by
    have : Nontrivial (Cx R3) := inferInstance
    exact Fin.pos_iff_nonempty.1 Module.finrank_pos
  exact ⟨d, α, z, z', p, N, r, e, h1, h2, rfl, (h3 p z z' h2 rfl).1, (h3 p z z' h2 rfl).2, rfl, fun _ => rfl,
    α.isStrongBundleRetraction_hat R3 hβ e N r (a := id) r.isScSmooth (mapsTo_id _),
    fun ξ => N.hatOp_zero _ le_rfl e hβ 0 ξ, fun a ha hp => N.exists_hatOp_ne le_rfl e hβ (fun _ _ _ => rfl) ha hp⟩

end SFT
