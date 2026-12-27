import SFT.Orientation.ManyCylinders
import SFT.Orientation.CurveCylinders
import SFT.Hamiltonian.CylinderWords

/-!
# The trivial cylinders of a floor have the orientation `1 ⊗ 1*`

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and Proposition 1.7.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15 and 18.4.

In the coordinates `FaceBlock` at a building with two floors the operator over the trivial cylinders is an isomorphism `L_C`, and `IsReferenceOrientation` asks that its orientation `oc` is transported to `1 ⊗ 1*`. Here this is proved for the orientation of the cylinders which is made from the orientations of the periodic orbits.

**The order of the ends.** The clause on `oc` contains no order. The order occurs where `oc` is computed: the cylinders are split off from the words of the floors, and in `Building.uppSplit`, `Building.lowSplit` every cylinder has the word (positive end, negative end). For a cylinder of the upper floor the positive end is the free end and the negative
end is at the interface, for a cylinder of the lower floor the positive end is at the interface and the negative end is free. This is the order `pairList` of `IsCylUnion.exists_constrOr_eq_unitOr` (`uppSplit_eq`, `lowSplit_eq`). So the two agree, and by `Building.faceSign_eq_cylinders` the sign which remains is `faceSign`. The pairs
(negative end of the upper floor, positive end of the lower floor) in the word of `faceSign` are the pairs at the interface; they belong to two different floors and are not the two ends of one cylinder.

* `IsCylUnion.exists_constrOr_eq_sgZ`: any other order of the ends; for (negative end, positive end) at one cylinder over an odd orbit the sign is `-1`.
* **`exists_constrOr_eq_unitOr_cylConV`**: the statement for the part of a floor which consists of trivial cylinders, with the constraints of the floor. No cylinder at all is allowed.
* **`Orientation.tr_glue_eq_unitOr`**, `exists_clause_cylinders`: the clause `tr cc oc = 1 ⊗ 1*` for an operator which corresponds to the operator of the cylinders in some coordinates.
* `exists_isCylUnion`: the hypotheses can be satisfied, for every good orbit.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

/-! ## 1. The clause in coordinates -/

namespace Orientation

variable {E₀ F₀ E₁ F₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  {A : E₀ ≃L[ℝ] E₁} {Γ : F₀ ≃L[ℝ] F₁} {D : FredholmOp E₀ F₀} {Tc L : FredholmOp E₁ F₁}

/-- **The clause on `oc`, in coordinates.** Let `D` be an isomorphism with the orientation `1 ⊗ 1*`, and let the coordinates `A`, `Γ` take `D` exactly to `L`. For every `T_c` which differs from `L` by a compact operator the image `oc` of the orientation of `D` in `det T_c` is transported to `1 ⊗ 1*` over `L`. -/
theorem tr_glue_eq_unitOr (hA : ∀ v, L.1 (A v) = Γ (D.1 v)) {r : Or D} (hr : ∃ hI : IsIso D, r = unitOr hI) (hL : IsIso L) (cc : Cpt Tc L) (nc : SFT.Orientation.Near A Γ D Tc) : tr cc (glue nc r) = unitOr hL := by
  obtain ⟨hI, rfl⟩ := hr
  have n₀ : SFT.Orientation.Near A Γ D L := near_of_eq hA
  rw [← glue_refl_eq_tr cc, glue_glue nc (near_refl cc) (nc.trans (near_refl cc)), glue_congr (nc.trans (near_refl cc)) n₀ (fun _ => rfl) (fun _ => rfl), glue_eq_conjOr n₀ hA, conjOr_unitOr hI hL]

/-- The same with the coordinates over `T_c`. -/
theorem exists_near_tr_eq_unitOr (hA : ∀ v, L.1 (A v) = Γ (D.1 v)) {r : Or D} (hr : ∃ hI : IsIso D, r = unitOr hI) (hL : IsIso L) (cc : Cpt Tc L) : ∃ nc : SFT.Orientation.Near A Γ D Tc, tr cc (glue nc r) = unitOr hL := by
  have h1 : SFT.Orientation.Near (A.trans (ContinuousLinearEquiv.refl ℝ E₁)) (Γ.trans (ContinuousLinearEquiv.refl ℝ F₁)) D Tc := (near_of_eq hA).trans (near_refl cc.symm)
  have nc : SFT.Orientation.Near A Γ D Tc := h1
  exact ⟨nc, tr_glue_eq_unitOr hA hr hL cc nc⟩

end Orientation

/-! ## 2. The order of the ends -/

section Words

open Weyl GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {k : ℕ} {δ : OrbitsStar H → ℝ} {v u : Building H k δ} {bp : orbits H → Q}

/-- **The cylinders of the upper floor**: the positive end is the free end, the negative end is at the interface. -/
theorem uppSplit_eq (M : Building.PMatching v u) (d : Building.Deco bp v) (d' : Building.Deco bp u) :
    Building.uppSplit M d d' = (d'.P.map Sum.inr).map own ++ (d'.N.map Sum.inr).map own ++ SFT.pairList fre ifc ((Building.freePos M d).map Sum.inl) := rfl

/-- **The cylinders of the lower floor**: the positive end is at the interface, the negative end is the free end. -/
theorem lowSplit_eq (M : Building.PMatching v u) (d : Building.Deco bp v) (d' : Building.Deco bp u) :
    Building.lowSplit M d d' = (d.P.map Sum.inl).map own ++ (d.N.map Sum.inl).map own ++ SFT.pairList ifc fre ((Building.freeNeg M d').map Sum.inr) := rfl

end Words

open NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

/-- **Any order of the ends**: the sign is the Koszul sign for the parities of the periodic orbits, relative to the order `pairList`. For one cylinder and the order (negative end, positive end) it is `(-1)^{|P|}`. -/
theorem IsCylUnion.exists_constrOr_eq_sgZ (𝒜 : Ambient J Φ) {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] [DecidableEq W.Γ] {𝒪 : OrbitData W J a u}
    (hU : 𝒪.Uses 𝔉 m) (D₀ : PunctChoice W J a u) {C : Type} [Fintype C] {p n' : C → W.Γ} {z : C → X.S} (hC : IsCylUnion 𝒪 p n' z) {lC : List C} (hn : lC.Nodup) (hm : ∀ q, q ∈ lC) {l' : List W.Γ} (hp : (pairList p n' lC).Perm l') (hl : l'.Nodup) (hl' : ∀ x, x ∈ l')
    {N : C → Type} [∀ q, NormedAddCommGroup (N q)] [∀ q, NormedSpace ℝ (N q)] [∀ q, FiniteDimensional ℝ (N q)] [∀ q, CompleteSpace (N q)] {Λ : ∀ q, ℝ × (ι → ℝ) →L[ℝ] N q} (ht : IsPtTransversal Φ a u z Λ)
    {V X₀ : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [Subsingleton V] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] {JV : V →L[ℝ] V} (hJV : ∀ v, JV (JV v) = -v) (B : V →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m)
    (c : ConstraintCut (ptConstraint 𝒜 h D₀ hℓ m V z Λ) X₀) :
    ∃ hI : IsIso (c.op B (floorMapOp 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m)), constrOr c B (vcx hJV) (ptNormalOr ht) (floorConstOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (mapOr 𝒜 h hℓ hU hl hl')) = sgZ (Weyl.koszulExp (ptPr 𝒪 𝔉) (pairList p n' lC) l') (unitOr hI) := by
  have hl₀ := hp.nodup_iff.2 hl
  have hl₀' : ∀ x, x ∈ pairList p n' lC := fun x => hp.mem_iff.2 (hl' x)
  obtain ⟨hI, e⟩ := hC.exists_constrOr_eq_unitOr 𝒜 hℓ h hU D₀ hn hm rfl hl₀ hl₀' ht hJV B c
  refine ⟨hI, ?_⟩
  have e1 := mapOr_perm 𝒜 h hℓ hU hl₀ hl₀' hp
  rw [koszulExp_reverse _ hp hl₀] at e1
  rw [e1, sgZ, floorConstOr_sgn, constrOr_sgn, e]; rfl

/-! ## 3. The part of a floor which consists of trivial cylinders -/

section Floor

variable {X : NodedSurface} {W : EndSystem X} (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) (𝒰 : W.Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ] {K : Type} [Fintype K] {𝓁 : FloorLevels W K}
  {P : Type} [Fintype P] {N : P → Type} [∀ p, NormedAddCommGroup (N p)] [∀ p, NormedSpace ℝ (N p)] [∀ p, FiniteDimensional ℝ (N p)] [∀ p, CompleteSpace (N p)] (𝒦 : PointCon 𝓁 ι P N)

attribute [local instance] Classical.propDecidable

include 𝒜 h in
/-- The constraints of the floor are transversal at the points on the cylinders. -/
theorem PointCon.isPtTransversal_ptAt (ht : 𝒦.IsTransversal Φ a u) (i : Bool) : IsPtTransversal Φ (fun y => a (𝒰.val i y)) (fun y => u (𝒰.val i y)) (𝒦.ptAt 𝒰 i) (fun q : {p // 𝒦.pt p ∈ 𝒰.U i} => 𝒦.L q.1) := fun q => by
  have h1 : 𝒰.val i (𝒦.ptAt 𝒰 i q) = 𝒦.pt q.1 := 𝒦.val_ptAt i q
  have h2 : 𝒰.val i (𝒦.ptAt 𝒰 i q) ∉ W.pts := h1 ▸ 𝒦.off q.1
  have h3 : (𝒰.surf i).d (ambMap Φ (fun y => a (𝒰.val i y)) fun y => u (𝒰.val i y)) (𝒦.ptAt 𝒰 i q) = X.d (ambMap Φ a u) (𝒦.pt q.1) :=
    (d_part (hU := 𝒰.closed i) (h := ambMap Φ a u) ((smooth_ambMap 𝒜 (h.smooth _ h2).1 (h.smooth _ h2).2).mdifferentiableAt (n := ∞) (by simp))).trans (congrArg (X.d (ambMap Φ a u)) h1)
  rw [h3]
  exact ht q.1

/-- **The trivial cylinders of a floor.** The part `false` of the floor consists of trivial cylinders over good orbits, with exactly one of the constraint points of the floor on each; no cylinder at all is allowed. The punctures have the order (positive end, negative end) at every cylinder, as in `Building.uppSplit` and `Building.lowSplit`; the
order of the cylinders is arbitrary. The variations of the complex structure are `0` on this part. Then the operator on the kernel of the constraints is an isomorphism with the orientation `1 ⊗ 1*`. -/
theorem exists_constrOr_eq_unitOr_cylConV {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} [DecidableEq (𝒰.sys false).Γ] {𝒪 : OrbitData (𝒰.sys false) J (fun y => a (𝒰.val false y)) fun y => u (𝒰.val false y)} (hU : 𝒪.Uses 𝔉 m) (ht : 𝒦.IsTransversal Φ a u)
    {p n' : {p // 𝒦.pt p ∈ 𝒰.U false} → (𝒰.sys false).Γ} (hC : IsCylUnion 𝒪 p n' (𝒦.ptAt 𝒰 false)) {lC : List {p // 𝒦.pt p ∈ 𝒰.U false}} (hn : lC.Nodup) (hm : ∀ q, q ∈ lC) {l : List (𝒰.sys false).Γ} (el : l = pairList p n' lC) (hl : l.Nodup) (hl' : ∀ x, x ∈ l)
    {V' : Bool → Type} [∀ i, NormedAddCommGroup (V' i)] [∀ i, NormedSpace ℝ (V' i)] [∀ i, FiniteDimensional ℝ (V' i)] [∀ i, CompleteSpace (V' i)] [Subsingleton (V' false)] {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] {JV : V' false →L[ℝ] V' false} (hJV : ∀ v, JV (JV v) = -v)
    (B : V' false →L[ℝ] (mapBundle 𝒜 (𝒰.restr_map h false)).sp ℓ hℓ m) (c : ConstraintCut (cylConV 𝒜 h D₀ hℓ m 𝒰 V' 𝒦) X₁) :
    ∃ hI : IsIso (c.op B (floorMapOp 𝒜 (𝒰.restr_map h false) 𝒪.hasOrbitEnds (𝒰.choice D₀ false) hℓ m)),
      constrOr c B (vcx hJV) (ptNormalOr (𝒦.isPtTransversal_ptAt 𝒜 h 𝒰 ht false)) (floorConstOr 𝒜 (𝒰.restr_map h false) 𝒪.hasOrbitEnds (𝒰.choice D₀ false) hℓ m (mapOr 𝒜 (𝒰.restr_map h false) hℓ hU hl hl')) = unitOr hI :=
  hC.exists_constrOr_eq_unitOr 𝒜 hℓ (𝒰.restr_map h false) hU (𝒰.choice D₀ false) hn hm el hl hl' (N := fun q => N q.1) (Λ := fun q => 𝒦.L q.1) (𝒦.isPtTransversal_ptAt 𝒜 h 𝒰 ht false) (V := V' false) hJV B c

/-- **The clause on `oc` of `IsReferenceOrientation`.** If the coordinates `A`, `Γ` take the operator of the cylinders on the kernel of the constraints exactly to an isomorphism `L` (there `L = L_C`), and `T_c` differs from `L` by a compact operator, then the image `oc` of the orientation of the cylinders in `det T_c` satisfies `tr cc oc = 1 ⊗ 1*`. -/
theorem exists_clause_cylinders {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} [DecidableEq (𝒰.sys false).Γ] {𝒪 : OrbitData (𝒰.sys false) J (fun y => a (𝒰.val false y)) fun y => u (𝒰.val false y)} (hU : 𝒪.Uses 𝔉 m) (ht : 𝒦.IsTransversal Φ a u)
    {p n' : {p // 𝒦.pt p ∈ 𝒰.U false} → (𝒰.sys false).Γ} (hC : IsCylUnion 𝒪 p n' (𝒦.ptAt 𝒰 false)) {lC : List {p // 𝒦.pt p ∈ 𝒰.U false}} (hn : lC.Nodup) (hm : ∀ q, q ∈ lC) {l : List (𝒰.sys false).Γ} (el : l = pairList p n' lC) (hl : l.Nodup) (hl' : ∀ x, x ∈ l)
    {V' : Bool → Type} [∀ i, NormedAddCommGroup (V' i)] [∀ i, NormedSpace ℝ (V' i)] [∀ i, FiniteDimensional ℝ (V' i)] [∀ i, CompleteSpace (V' i)] [Subsingleton (V' false)] {X₁ : Type} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] {JV : V' false →L[ℝ] V' false} (hJV : ∀ v, JV (JV v) = -v)
    (B : V' false →L[ℝ] (mapBundle 𝒜 (𝒰.restr_map h false)).sp ℓ hℓ m) (c : ConstraintCut (cylConV 𝒜 h D₀ hℓ m 𝒰 V' 𝒦) X₁)
    {TC KC : Type*} [NormedAddCommGroup TC] [NormedSpace ℝ TC] [CompleteSpace TC] [NormedAddCommGroup KC] [NormedSpace ℝ KC] [CompleteSpace KC] {Tc L : FredholmOp TC KC} (hL : IsIso L) (cc : Cpt Tc L) {A : X₁ ≃L[ℝ] TC} {Γ : (mapBundle 𝒜 (𝒰.restr_map h false)).sp ℓ hℓ m ≃L[ℝ] KC}
    (hA : ∀ v, L.1 (A v) = Γ ((c.op B (floorMapOp 𝒜 (𝒰.restr_map h false) 𝒪.hasOrbitEnds (𝒰.choice D₀ false) hℓ m)).1 v)) :
    ∃ nc : SFT.Orientation.Near A Γ (c.op B (floorMapOp 𝒜 (𝒰.restr_map h false) 𝒪.hasOrbitEnds (𝒰.choice D₀ false) hℓ m)) Tc,
      tr cc (glue nc (constrOr c B (vcx hJV) (ptNormalOr (𝒦.isPtTransversal_ptAt 𝒜 h 𝒰 ht false)) (floorConstOr 𝒜 (𝒰.restr_map h false) 𝒪.hasOrbitEnds (𝒰.choice D₀ false) hℓ m (mapOr 𝒜 (𝒰.restr_map h false) hℓ hU hl hl')))) = unitOr hL := by
  have h1 := exists_constrOr_eq_unitOr_cylConV 𝒜 h D₀ hℓ m 𝒰 𝒦 hU ht hC hn hm el hl hl' hJV B c
  generalize constrOr c B _ _ _ = r at h1 ⊢
  generalize c.op B _ = D at hA r h1 ⊢
  exact exists_near_tr_eq_unitOr hA h1 hL cc

end Floor

/-! ## 4. The hypotheses can be satisfied -/

/-- A trivial cylinder over a good orbit with a point off the punctures. -/
theorem OrbitData.IsCylinder.isCylUnion {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} {𝒪 : OrbitData W J a u} {p n' : W.Γ} (hC : 𝒪.IsCylinder p n') (hg : ¬ IsBad H (𝒪.P p)) {z : X.S} (hz : z ∉ W.pts) : IsCylUnion 𝒪 (fun _ : Unit => p) (fun _ => n') fun _ => z where
  cover x := ⟨(), hC.conn ▸ mem_univ x⟩
  disj _ _ _ := rfl
  pts y hy := ⟨(), hC.pts y hy⟩
  ne _ := hC.ne
  neg _ := hC.conn ▸ mem_univ _
  cyl _ := ⟨_, _, hC.coord, 𝒪.γ p, (𝒪.end_ p).mem, 𝒪.c p, fun r => ⟨hC.a_eq r, hC.u_eq r⟩⟩
  weight _ := hC.w_eq
  good _ := hg
  mem _ := hC.conn ▸ mem_univ _
  off _ := hz

theorem OrbitData.IsCylinder.exists_off {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} {𝒪 : OrbitData W J a u} {p n' : W.Γ} (hC : 𝒪.IsCylinder p n') : ∃ z, z ∉ W.pts := by
  have h1 : (1 : ℂ) ∈ (𝒪.φ p).target := hC.coord.target ▸ mem_univ _
  refine ⟨(𝒪.φ p).symm 1, fun h' => ?_⟩
  rcases hC.pts _ h' with e | e
  · have h2 := (𝒪.φ p).right_inv h1
    rw [e, hC.coord.pos.2.1] at h2
    exact zero_ne_one h2
  · have h2 := (𝒪.φ p).map_target h1
    rw [hC.source, e] at h2
    exact h2 rfl

/-- **The hypotheses `IsCylUnion` can be satisfied**: by the trivial cylinder over every good orbit. -/
theorem exists_isCylUnion {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ) (hlt : ∀ m, δ m < 2 * Real.pi) (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (ha : ∀ m, IsAdmissibleWeight J P (δ m)) (hg : ¬ IsBad H P) (ψ : SpecialCoord J (stdCS (n - 1))) (hψ : ψ.loop = γ.1) :
    ∃ (𝒪 : OrbitData (cylSys δ h0 hmono hlt) J (cylA P) (cylU P γ)) (p n' : Unit → (cylSys δ h0 hmono hlt).Γ) (z : Unit → (spheres Unit).S), IsCylUnion 𝒪 p n' z := by
  obtain ⟨𝒪, hC, hP', -⟩ := exists_isCylinder (h0 := h0) (hmono := hmono) (hlt := hlt) hP hγ ha ψ hψ
  obtain ⟨z, hz⟩ := hC.exists_off
  exact ⟨𝒪, _, _, fun _ => z, hC.isCylUnion (by rw [hP']; exact hg) hz⟩

end SFT
