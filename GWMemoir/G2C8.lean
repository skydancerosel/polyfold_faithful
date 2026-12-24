import GWMemoir.G2C6
import GWMemoir.G2C7
import GWMemoir.G1YC4

/-!
# Bundle data on slices of a uniformizer

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98), Theorems
1.10, 1.11, 4.6; 2021 book, Definitions 17.7.1, 17.7.2 and 19.1.2.

`Ψ : G ⋉ O → C` is a uniformizer with bundle data `D`, and `s` a slice (`G1ycSl Ψ`): a subgroup `H`
and an open `H`-invariant `V ⊆ O`, with the uniformizer `H ⋉ V → C`.

* **`g2cSlDat D s`**: the bundle data over the slice: the restriction of `K` to `V` with the action
  of `H`; `g2cSlDat_locBd`: the map to `K` is locally a strong bundle isomorphism.
* **`g2cSlT D s`**: for a family of slices the cocycle `T_h = (action of g)`, `g` the group element
  of the transition `h`; **`g2cSl_loc`**: the local condition.
* **`g2cSl_data`**: `G2cData` for a finite family of slices which meet all orbits.
* `g2cSlG`, **`g2cSl_sec`**, **`g2cSl_stmt`**: a `G`-equivariant section `g` over `Ψ` with the
  properties of the Cauchy–Riemann section and the chart statements gives those over the slices.
Theorem 1.11 and the index for the family of slices are in `GWMemoir.G2C9` (`g2cSl_family`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.StrongPolyfoldBundle
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

open GroupoidStr (TransitionSet)

/-! ## 1. The restriction of the bundle data to a slice -/

section Dat

variable {C : GroupoidalCategory.{1}} {Ψ : C.Uniformizer} {F : Type 1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] (D : GwIsoBunData Ψ F) (s : G1ycSl Ψ)

/-- The total space of the restriction: `{(v, k) : p k = v}`. -/
abbrev G2cSlK : Type 1 := pullbackSpace D.p (Subtype.val : s.V → Ψ.O)

instance : ParacompactSpace (G2cSlK D s) :=
  paracompactSpace_pullbackSpace (Ψ.P.restrictOpen s.isOpen) D.B

instance : Nonempty s.V := s.nonempty

/-- The action `h (v, k) = (h v, h k)`. -/
instance : MulAction s.H (G2cSlK D s) where
  smul h k := ⟨(h • k.1.1, h.1 • k.1.2), by
    change D.p (h.1 • k.1.2) = h.1 • k.1.1.1
    rw [D.p_smul, show D.p k.1.2 = k.1.1.1 from k.2]⟩
  one_smul k := Subtype.ext (Prod.ext (one_smul _ _) (one_smul _ _))
  mul_smul g h k := Subtype.ext (Prod.ext (mul_smul _ _ _) (mul_smul _ _ _))

theorem g2cSl_smul_snd (h : s.H) (k : G2cSlK D s) : (h • k).1.2 = h.1 • k.1.2 := rfl

/-- The strong bundle `K|V → V`. -/
abbrev g2cSlB : StrongBundle (Ψ.P.restrictOpen s.isOpen)
    (pullbackProj D.p (Subtype.val : s.V → Ψ.O)) := D.B.restrictOpen s.isOpen

/-- The inclusion `K|V → K` as a local strong bundle isomorphism. -/
abbrev g2cSlIso : LocalIso (g2cSlB D s) D.B univ s.V := D.B.restrictIso s.isOpen

theorem g2cSlIso_mb : MBLocIso (g2cSlB D s) D.B (Subtype.val : s.V → Ψ.O)
    (fun k : G2cSlK D s => k.1.2) univ s.V :=
  let L := g2cSlIso D s
  ⟨L.covers, ⟨_, L.base⟩, ⟨_, L.zero⟩, ⟨_, _, L.oneVal_Φ₁, L.one⟩⟩

/-- The action of `h ∈ H` on `K|V` is a local strong bundle isomorphism over all of `V`. -/
theorem g2cSl_smul_mb (h : s.H) : MBLocIso (g2cSlB D s) (g2cSlB D s) (fun v : s.V => h • v)
    (fun k => h • k) univ univ := by
  have h1 := g2cSlIso_mb D s
  have himg : (fun q : Ψ.O => h.1 • q) '' s.V = s.V := by
    ext q
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact s.smul_mem _ h.2 _ hv
    · intro hq
      exact ⟨h.1⁻¹ • q, s.smul_mem _ (inv_mem h.2) _ hq, smul_inv_smul _ _⟩
  have h2 := (g2c_smul_locIso D h.1).restrict s.isOpen (subset_univ _)
  rw [himg] at h2
  have h3 : MBLocIso D.B (g2cSlB D s) (g2cSlIso D s).g (g2cSlIso D s).Ψ s.V univ :=
    let L := (g2cSlIso D s).symm
    ⟨L.covers, ⟨_, L.base⟩, ⟨_, L.zero⟩, ⟨_, _, L.oneVal_Φ₁, L.one⟩⟩
  refine (h3.comp (h2.comp h1)).congr (fun v _ => ?_) fun k _ => ?_
  · exact (g2cSlIso D s).base.left_inv (h • v) (mem_univ _)
  · exact (g2cSlIso D s).zero.left_inv (h • k) (mem_univ _)

/-- The action of `h ∈ H` on `K|V` is a strong bundle map. -/
theorem g2cSl_smul_map (h : s.H) : (g2cSlB D s).IsStrongBundleMap (g2cSlB D s)
    (fun v : s.V => h • v) (fun k => h • k) := by
  have hl := g2cSl_smul_mb D s h
  obtain ⟨Ψ0, hΨ0⟩ := hl.zero
  obtain ⟨Φ₁, Ψ₁, hΦ₁, hd⟩ := hl.one
  have hmo : MapsTo (fun k : G2cSlK D s => h • k) (g2cSlB D s).oneSet (g2cSlB D s).oneSet :=
    fun k hk => by
      have e := hΦ₁ ((g2cSlB D s).oneMk k hk) (mem_univ _)
      rw [oneVal_oneMk] at e
      change h • k ∈ _
      rw [← e]
      exact oneVal_mem _ _
  refine isStrongBundleMap_of_local (fun _ => rfl) (fun v => ?_) hmo fun v =>
    ⟨univ, isOpen_univ, mem_univ _, hΨ0.isScSmoothOn, hd.isScSmoothOn.congr fun u hu => ?_⟩
  · have hq := (D.isStrongBundleMap_smul h.1).fiber_linear v.1
    let e := pullbackFiberCLE (P := D.p) (f := (Subtype.val : s.V → Ψ.O)) v
    let e' := pullbackFiberCLE (P := D.p) (f := (Subtype.val : s.V → Ψ.O)) (h • v)
    let l : _ →ₗ[ℝ] _ := e'.symm.toLinearEquiv.toLinearMap.comp ((hq.mk' _).comp
      e.toLinearEquiv.toLinearMap)
    have key : ∀ k, fiberRestrict (pullbackProj D.p (Subtype.val : s.V → Ψ.O))
        (pullbackProj D.p (Subtype.val : s.V → Ψ.O)) (fun v : s.V => h • v)
        (fun k : G2cSlK D s => h • k) (fun _ => rfl) v k = l k := fun k => by
      apply e'.injective
      exact (e'.apply_symm_apply _).symm
    exact ⟨fun a b => by rw [key, key, key, map_add], fun c a => by rw [key, key, map_smul]⟩
  · apply (g2cSlB D s).oneVal_injective
    rw [hΦ₁ u hu, oneVal_oneRestrict]

/-- **The bundle data over a slice.** -/
def g2cSlDat : GwIsoBunData s.unif F where
  rep :=
    { L := fun v : s.V => D.rep.L v.1
      isClosed_L := fun v : s.V => D.rep.isClosed_L v.1
      act := fun h : s.H => D.rep.act h.1
      act_one := D.rep.act_one
      act_mul := fun (g h : s.H) => D.rep.act_mul g.1 h.1
      act_mem := fun (h : s.H) (v : s.V) w hw => D.rep.act_mem h.1 v.1 w hw }
  K := G2cSlK D s
  p := pullbackProj D.p (Subtype.val : s.V → Ψ.O)
  addK := fun v : s.V =>
    (inferInstance : AddCommGroup (pullbackProj D.p (Subtype.val : s.V → Ψ.O) ⁻¹' {v}))
  modK := fun v : s.V =>
    (inferInstance : Module ℝ (pullbackProj D.p (Subtype.val : s.V → Ψ.O) ⁻¹' {v}))
  B := g2cSlB D s
  actK := (inferInstance : MulAction s.H (G2cSlK D s))
  p_smul := fun _ _ => rfl
  isStrongBundleMap_smul := g2cSl_smul_map D s
  fiber := fun v : s.V => (pullbackFiberCLE (P := D.p) (f := (Subtype.val : s.V → Ψ.O)) v).trans
    (D.fiber v.1)
  fiber_smul := fun (h : s.H) (k : G2cSlK D s) => by
    have hk : D.p k.1.2 = k.1.1.1 := k.2
    have hk' : D.p (h.1 • k.1.2) = h.1 • k.1.1.1 := by rw [D.p_smul, hk]
    change (D.fiber (h.1 • k.1.1.1) ⟨h.1 • k.1.2, hk'⟩ : F) =
      D.rep.act h.1 (D.fiber k.1.1.1 ⟨k.1.2, hk⟩)
    rw [D.fiber_of_eq _ hk', D.fiber_of_eq _ hk, D.ι_smul]

theorem g2cSlDat_ι (k : G2cSlK D s) : (g2cSlDat D s).ι k = D.ι k.1.2 :=
  D.fiber_of_eq k.1.2 k.2

theorem g2cSlDat_lift (v : s.V) (w : D.rep.L v.1) :
    ((g2cSlDat D s).lift v w : G2cSlK D s).1.2 = D.lift v.1 w := rfl

/-- **The map `K|V → K` is locally a strong bundle isomorphism.** -/
theorem g2cSlDat_locBd : G2cLocBd (g2cSlDat D s).B D.B (Subtype.val : s.V → Ψ.O)
    (fun k : G2cSlK D s => k.1.2) := fun _ =>
  ⟨univ, s.V, mem_univ _, g2cSlIso_mb D s, fun x hx =>
    ⟨_, (g2cSlIso D s).fiber_linear x x.1 hx rfl⟩⟩

end Dat

/-! ## 2. The cocycle of a family of slices -/

section Coc

variable {C : GroupoidalCategory.{1}} {Ψ : C.Uniformizer} {F : Type 1} [NormedAddCommGroup F]
  [NormedSpace ℝ F] (D : GwIsoBunData Ψ F) {κ : Type*} (s : κ → G1ycSl Ψ)

/-- **The cocycle of a family of slices**: `T_h` is the action of the group element of `h`. -/
def g2cSlT : G2cCocycle (Φ := fun i => (s i).unif) (F := fun _ => F) fun i => g2cSlDat D (s i) where
  T i j h := gwIsoBun_actL D.rep (g1ycSlLam h) (g1ycSlLam_smul h)
  T_comp i j k a b h v w hw := by
    change D.rep.act (g1ycSlLam _) (v : F) = D.rep.act (g1ycSlLam a) (w : F)
    have hw' : (w : F) = D.rep.act (g1ycSlLam b) (v : F) := hw
    rw [g1ycSlLam_comp a b h, D.rep.act_mul, hw']
  T_hat i g q v := by
    change D.rep.act (g1ycSlLam _) (v : F) = D.rep.act (show (s i).H from g).1 (v : F)
    rw [show g1ycSlLam ((s i).unif.hat (g, q)) = (show (s i).H from g).1 from g1ycSlLam_eq rfl]

theorem g2cSlT_apply (i j : κ) (h : (s i).unif.Trans (s j).unif)
    (v : (g2cSlDat D (s i)).rep.L h.src) :
    ((g2cSlT D s).T i j h v : F) = D.rep.act (g1ycSlLam h) (v : F) := rfl

/-- **The local condition for slices**: near `h` the bundle map is the action of the group element
of `h`. -/
theorem g2cSl_loc (i j : κ) : G2cLoc (g1ycSlInv s) (g2cSlT D s) i j := by
  intro h
  let g : Ψ.G := g1ycSlLam h
  have := Ψ.continuousConstSMul
  let V : Set (s i).V := {v | g • v.1 ∈ (s j).V}
  have hVo : IsOpen V :=
    (s j).isOpen.preimage ((continuous_const_smul g).comp continuous_subtype_val)
  let Lj := (g2cSlIso D (s j)).symm
  have m1 := (g2cSlIso_mb D (s i)).restrict hVo (subset_univ _)
  have m2 := (g2c_smul_locIso D g).restrict m1.isOpen' (subset_univ _)
  have m3 : MBLocIso D.B (g2cSlB D (s j)) Lj.ϕ Lj.Φ (s j).V univ :=
    ⟨Lj.covers, ⟨_, Lj.base⟩, ⟨_, Lj.zero⟩, ⟨_, _, Lj.oneVal_Φ₁, Lj.one⟩⟩
  have hsub : (fun q : Ψ.O => g • q) '' (Subtype.val '' V) ⊆ (s j).V := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact hv
  have m := (m3.restrict m2.isOpen' hsub).comp (m2.comp m1)
  rw [← image_comp, ← image_comp] at m
  have hb : ∀ v ∈ V, g • v.1 = (Lj.ϕ (g • v.1)).1 := fun v hv =>
    ((g2cSlIso D (s j)).base.right_inv _ hv).symm
  refine ⟨V, _, fun _ => g, _, ?_, m, continuousOn_const, fun v hv => ?_⟩
  · change g • (h.src : (s i).V).1 ∈ (s j).V
    rw [show g • (h.src : (s i).V).1 = (h.tgt : (s j).V).1 from g1ycSlLam_smul h]
    exact Subtype.property _
  · refine ⟨g1ycSlTr g v (Lj.ϕ (g • v.1)) (hb v hv), rfl, rfl, g1ycSlLam_tr _ _ _ _, ?_⟩
    intro k hk
    let k' : G2cSlK D (s i) := k
    have hk' : D.p k'.1.2 = v.1 := k'.2.trans (congrArg Subtype.val hk)
    have e : (Lj.Φ (g • k'.1.2)).1.2 = g • k'.1.2 :=
      (g2cSlIso D (s j)).zero.right_inv _ (by
        change D.p (g • k'.1.2) ∈ (s j).V
        rw [D.p_smul, hk']; exact hv)
    refine (g2cSlDat_ι D (s j) _).trans ?_
    refine (congrArg D.ι e).trans ((D.ι_smul g _).trans ?_)
    exact congrArg₂ (fun (γ : Ψ.G) (w : F) => D.rep.act γ w)
      (g1ycSlLam_tr g v (Lj.ϕ (g • v.1)) (hb v hv)).symm
      (((g2cSlDat D (s i)).fiber_of_eq k hk).trans (g2cSlDat_ι D (s i) k')).symm

/-- **`G2cData` for a finite family of slices** of a tangent-faithful `Ψ` with second countable `O`,
if `Ψ` meets all isomorphism classes and the slices meet all orbits. -/
theorem g2cSl_data [Finite κ] (hΨ : ∀ α, ∃ q, C.toGroupoidStr.Isomorphic α (Ψ.obj q))
    (hs : ∀ q : Ψ.O, ∃ i, ∃ g : Ψ.G, g • q ∈ (s i).V) (hsc : SecondCountableTopology Ψ.O)
    (htf : ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y) :
    G2cData (g1ycSlInv s) (g2cSlT D s) where
  base := g1ycSl_data s hΨ hs hsc htf
  loc i j _ := .inl (g2cSl_loc D s i j)

/-! ## 3. Sections over the slices -/

variable (g : ∀ q, D.rep.L q)

/-- The section over the slices. -/
def g2cSlG (i : κ) (v : (s i).unif.O) : (g2cSlDat D (s i)).rep.L v :=
  g (show (s i).V from v).1

/-- **The chart statements over the slices** from those over `Ψ`. -/
theorem g2cSl_stmt {d : ℤ} (h : G2cChartStmt D.B (fun q => D.lift q (g q)) d) (i : κ) :
    G2cChartStmt (g2cSlDat D (s i)).B
      (fun v => (g2cSlDat D (s i)).lift v (g2cSlG D s g i v)) d :=
  h.pull (g2cSlDat_locBd D (s i)) (fun v => (g2cSlDat D (s i)).p_lift v _) fun _ => rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ} {J : AlmostComplexStructure E Q}

variable (Lb : StableMapLabel om m k δ C) (J) in
/-- **The conditions on an equivariant section over one uniformizer**: `g(h q) = h g(q)`, zero where
`∂̄_J` is, and only there if `∂̄_J` is continuous. -/
structure G2cEqSec : Prop where
  equiv : ∀ (h : Ψ.G) q, D.rep.act h (g q) = g (h • q)
  zero0 : ∀ q, (Lb.obj (Ψ.obj q)).dbar J = 0 → g q = 0
  zero1 : ∀ q, g q = 0 → IsContForm (Lb.obj (Ψ.obj q)).u ((Lb.obj (Ψ.obj q)).dbar J) →
    (Lb.obj (Ψ.obj q)).dbar J = 0

/-- **The section over the slices.** -/
theorem g2cSl_sec [CompleteSpace F] {Lb : StableMapLabel om m k δ C} (h : G2cEqSec D g J Lb) :
    G2cSec Lb J (g2cSlT D s) (g2cSlG D s g) where
  equiv i j a := Subtype.ext (by
    refine (h.equiv (g1ycSlLam a) (show (s i).V from a.src).1).trans ?_
    exact congrArg (fun q => (g q : F)) (g1ycSlLam_smul a))
  zero0 i v := h.zero0 (show (s i).V from v).1
  zero1 i v := h.zero1 (show (s i).V from v).1

end Coc

end GWMemoir
