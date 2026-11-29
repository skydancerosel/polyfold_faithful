import GWMemoir.IndexOkProj

/-!
# The Cauchy–Riemann operator of a holomorphic subbundle of the trivial bundle over the sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101, the
index `n(2 − 2g) + 2c₁(u*TQ)` of the linearized Cauchy–Riemann operator) and Proposition 4.23 (1),
(3) (p. 118), on `sphere3` at a constant map, for holomorphic line bundles of negative degree.

`GWMemoir.IndexOkProj` treats the quotient `E/L ≅ ker P` of the trivial bundle `S² × E` by a
holomorphic subbundle `L = im P` (`IsHoloProj`), with the operator `D_Q = (1 − P) ∂̄_{J₀}`.  Here
the subbundle itself is treated: since `∂̄(Pξ) = P ∂̄(Pξ)` (`iok_key_sub`), the operator
`D₀ = ∂̄_{J₀}` maps the sections of `L` to the forms with values in `L`, and

  `D_L ξ = ∂̄_{J₀} ξ`,  `ξ` a section of `im P`,

is the real Cauchy–Riemann operator of the induced holomorphic structure of `L`.

## The argument

`D_L` is regularizing since `D₀` is.  The index comes from the exact sequence

  `0 → ker D_L → ker D₀ → ker D_Q → coker D_L → coker D₀ = 0`,

with the maps `e ↦ e − Pe` (`inegPsi`) and `ξ ↦ [D₀ ξ]` (`inegPhi`).  The second is onto: a form
`η` with values in `L` is `D₀ x` for some `x` (`D₀` is onto), `x − Px ∈ ker D_Q`, and
`[η] = [D₀(x − Px)]` since `D₀(Px) = D_L(Px)`.  The range of `D_L` is closed: it is the trace
on the forms of `L` of `D₀(im P + ker D₀)`, the image of a closed subspace containing `ker D₀`
under an open map.

## Main results

* `inegSec`, `inegFib`: the sections of `im P` and the `(0,1)`-forms with values in `im P`, as
  sc-subspaces of `secSc` and `fibSc`;
* `inegOp`: the sc-operator `D_L`;
* **`inegOp_isScFredholm`**: if the kernel of `D_Q` on level `0` is finite-dimensional, `D_L` is
  sc-Fredholm of index `dim E − dim ker D_Q`, every level map is Fredholm of this index, and
  `dim coker D_L + dim E = dim ker D_Q + dim ker D_L`;
* `inegOp_add_iokOp`: `ind D_L + ind D_Q = ind D₀ = dim E`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The sc-spaces of sections and of forms with values in `im P` -/

section Sc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q} (A : SectionAtlas (E := E) sphere3 (fun _ => q))
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {P : sphere3.S → E →L[ℝ] E} (hP : IsHoloProj (J.J q) P)

/-- The sections of `im P`, level `0`: `M_P ξ = ξ`. -/
def inegSec0 : Submodule ℝ ((secSc A δ h0 hmono) 0) :=
  LinearMap.ker (ContinuousLinearMap.id ℝ _ - mulLvl A δ h0 hmono hP.smooth 0).toLinearMap

/-- The forms with values in `im P`, level `0`: `M_P η = η`. -/
def inegFib0 : Submodule ℝ ((fibSc J A δ h0 hmono) 0) :=
  LinearMap.ker (ContinuousLinearMap.id ℝ _ - iokMulF J A δ h0 hmono hP 0).toLinearMap

lemma mem_inegSec0 {x : (secSc A δ h0 hmono) 0} :
    x ∈ inegSec0 J A δ h0 hmono hP ↔ mulLvl A δ h0 hmono hP.smooth 0 x = x := by
  change x - mulLvl A δ h0 hmono hP.smooth 0 x = 0 ↔ _
  rw [sub_eq_zero, eq_comm]

lemma mem_inegFib0 {x : (fibSc J A δ h0 hmono) 0} :
    x ∈ inegFib0 J A δ h0 hmono hP ↔ iokMulF J A δ h0 hmono hP 0 x = x := by
  change x - iokMulF J A δ h0 hmono hP 0 x = 0 ↔ _
  rw [sub_eq_zero, eq_comm]

lemma inegSec0_closed : IsClosed (inegSec0 J A δ h0 hmono hP : Set ((secSc A δ h0 hmono) 0)) :=
  ContinuousLinearMap.isClosed_ker (ContinuousLinearMap.id ℝ _ - mulLvl A δ h0 hmono hP.smooth 0)

/-- **The sections of `im P` are an sc-subspace** of `H^{3,δ₀}_c(S², E)`. -/
theorem ineg_isScSubspace_sec :
    (secSc A δ h0 hmono).IsScSubspace (inegSec0 J A δ h0 hmono hP) :=
  ncGen_isScSubspace_of (iok_isScSubspace_top _) (inegSec0_closed J A δ h0 hmono hP)
    (fun n => mulLvl A δ h0 hmono hP.smooth n) (fun _ => ContinuousLinearMap.id ℝ _)
    (fun n x => iok_toBase_mulLvl J A δ h0 hmono hP n x) (fun _ _ => rfl)
    (fun x _ => (mem_inegSec0 J A δ h0 hmono hP).2 (iok_mulLvl_idem J A δ h0 hmono hP x))
    (fun _ _ => Submodule.mem_top) (fun _ hx => (mem_inegSec0 J A δ h0 hmono hP).1 hx)

/-- **The forms with values in `im P` are an sc-subspace** of the fibre. -/
theorem ineg_isScSubspace_fib :
    (fibSc J A δ h0 hmono).IsScSubspace (inegFib0 J A δ h0 hmono hP) :=
  ncGen_isScSubspace_of (iok_isScSubspace_top _)
    (ContinuousLinearMap.isClosed_ker (ContinuousLinearMap.id ℝ _ - iokMulF J A δ h0 hmono hP 0))
    (fun n => iokMulF J A δ h0 hmono hP n) (fun _ => ContinuousLinearMap.id ℝ _)
    (fun n x => iok_toBase_mulF J A δ h0 hmono hP n x) (fun _ _ => rfl)
    (fun x _ => (mem_inegFib0 J A δ h0 hmono hP).2 (iokMulF_idem J A δ h0 hmono hP x))
    (fun _ _ => Submodule.mem_top) (fun _ hx => (mem_inegFib0 J A δ h0 hmono hP).1 hx)

/-- **The sections of the subbundle**: `H^{3,δ₀}_c(S², im P)`, levels `H^{3+m,δ_m}`. -/
abbrev inegSec : ScBanach :=
  (secSc A δ h0 hmono).ofSubspace (ineg_isScSubspace_sec J A δ h0 hmono hP)

/-- **The `(0,1)`-forms with values in the subbundle**, levels `H^{2+m,δ_m}`. -/
abbrev inegFib : ScBanach :=
  (fibSc J A δ h0 hmono).ofSubspace (ineg_isScSubspace_fib J A δ h0 hmono hP)

/-- `D₀` maps the sections of `im P` to the forms with values in `im P`. -/
lemma ineg_crSc_mem (x : (secSc A δ h0 hmono) 0) (hx : x ∈ inegSec0 J A δ h0 hmono hP) :
    crSc J G δ h0 hmono 0 x ∈ inegFib0 J A δ h0 hmono hP := by
  rw [mem_inegFib0]
  rw [mem_inegSec0] at hx
  rw [← hx]
  exact (iok_key_sub J A G δ h0 hmono hP x).symm

/-- The level map of `D_L = ∂̄_{J₀}` on the sections of `im P`. -/
def inegOpLvl (m : ℕ) : (inegSec J A δ h0 hmono hP) m →L[ℝ] (inegFib J A δ h0 hmono hP) m :=
  ((crSc J G δ h0 hmono m).comp
    ((secSc A δ h0 hmono).levelSub (inegSec0 J A δ h0 hmono hP) m).subtypeL).codRestrict _
    fun x => by
      change (fibSc J A δ h0 hmono).toBase m (crSc J G δ h0 hmono m x.1) ∈
        inegFib0 J A δ h0 hmono hP
      rw [ScOperator.toBase_comm]
      exact ineg_crSc_mem J A G δ h0 hmono hP _ x.2

/-- **The Cauchy–Riemann operator of the subbundle**, `D_L ξ = ∂̄_{J₀} ξ`, as an sc-operator
from the sections of `im P` to the forms with values in `im P`. -/
def inegOp : ScOperator (inegSec J A δ h0 hmono hP) (inegFib J A δ h0 hmono hP) where
  lvl m := inegOpLvl J A G δ h0 hmono hP m
  incl_comm m x := by
    apply Subtype.ext
    change (fibSc J A δ h0 hmono).incl m (crSc J G δ h0 hmono (m + 1) x.1) =
      crSc J G δ h0 hmono m ((secSc A δ h0 hmono).incl m x.1)
    rw [(crSc J G δ h0 hmono).incl_comm]

lemma inegOp_val (m : ℕ) (x : (inegSec J A δ h0 hmono hP) m) :
    (inegOp J A G δ h0 hmono hP m x).1 = crSc J G δ h0 hmono m x.1 := rfl

end Sc

/-! ## 2. `D_L` is regularizing, and its range is closed -/

section Fredholm

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q} (A : SectionAtlas (E := E) sphere3 (fun _ => q))
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {P : sphere3.S → E →L[ℝ] E} (hP : IsHoloProj (J.J q) P)

/-- **`D_L` is regularizing** (`0 < δ₀`): it is the restriction of `D₀`. -/
theorem inegOp_isRegularizing (hδ : 0 < δ 0) : (inegOp J A G δ h0 hmono hP).IsRegularizing := by
  intro m e he
  have hreg := (crSc_isScFredholm_uncond J G δ h0 hmono hδ).isRegularizing
  obtain ⟨y, hy⟩ := he
  have hD : crSc J G δ h0 hmono 0 e.1 ∈ range ((fibSc J A δ h0 hmono).toBase m) :=
    ⟨y.1, ((fibSc J A δ h0 hmono).ofSubspaceScale_coe_toBase
      (ineg_isScSubspace_fib J A δ h0 hmono hP).isClosed m y).symm.trans
      (congrArg Subtype.val hy)⟩
  obtain ⟨x, hx⟩ := hreg m e.1 hD
  have hxm : x ∈ (secSc A δ h0 hmono).levelSub (inegSec0 J A δ h0 hmono hP) m := by
    rw [ScBanach.mem_levelSub, hx]; exact e.2
  exact ⟨⟨x, hxm⟩, Subtype.ext (((secSc A δ h0 hmono).ofSubspaceScale_coe_toBase
    (ineg_isScSubspace_sec J A δ h0 hmono hP).isClosed m _).trans hx)⟩

/-- The kernel of `D₀` on level `0`. -/
abbrev inegK0 : Submodule ℝ ((secSc A δ h0 hmono) 0) :=
  LinearMap.ker (crSc J G δ h0 hmono 0).toLinearMap

instance inegK0_fd : FiniteDimensional ℝ (inegK0 J A G δ h0 hmono) :=
  (kerCrScEquiv J G δ h0 hmono).finiteDimensional

/-- `D_L` on level `0` takes the values of `D₀` on `im P`. -/
lemma inegOp_mem_range_iff (w : (inegFib J A δ h0 hmono hP) 0) :
    w ∈ LinearMap.range (inegOp J A G δ h0 hmono hP 0).toLinearMap ↔
      w.1 ∈ crSc J G δ h0 hmono 0 '' (inegSec0 J A δ h0 hmono hP ⊔ inegK0 J A G δ h0 hmono :
        Submodule ℝ ((secSc A δ h0 hmono) 0)) := by
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨l.1, Submodule.mem_sup_left l.2, rfl⟩
  · rintro ⟨t, ht, hw⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 ht
    have hb' : crSc J G δ h0 hmono 0 b = 0 := hb
    refine ⟨⟨a, (ScBanach.mem_levelSub (secSc A δ h0 hmono)).2 ha⟩, Subtype.ext ?_⟩
    change crSc J G δ h0 hmono 0 a = w.1
    rw [← hw, map_add, hb', add_zero]

/-- **The range of `D_L` is closed** (`0 < δ₀`). -/
theorem inegOp_isClosed_range (hδ : 0 < δ 0) :
    IsClosed (LinearMap.range (inegOp J A G δ h0 hmono hP 0).toLinearMap :
      Set ((inegFib J A δ h0 hmono hP) 0)) := by
  set T : Submodule ℝ ((secSc A δ h0 hmono) 0) :=
    inegSec0 J A δ h0 hmono hP ⊔ inegK0 J A G δ h0 hmono with hT
  have hTc : IsClosed (T : Set ((secSc A δ h0 hmono) 0)) :=
    Submodule.isClosed_sup_finiteDimensional _ _ (inegSec0_closed J A δ h0 hmono hP)
  have hs := crSc_surjective J G δ h0 hmono hδ 0
  have hcompl :
      (crSc J G δ h0 hmono 0 '' (T : Set _))ᶜ = crSc J G δ h0 hmono 0 '' (T : Set _)ᶜ := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, rfl⟩ := hs y
      exact ⟨x, fun hx => hy ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩ ⟨t, ht, he⟩
      apply hx
      have hk : x - t ∈ inegK0 J A G δ h0 hmono := by
        change crSc J G δ h0 hmono 0 (x - t) = 0
        rw [map_sub, he, sub_self]
      have := T.add_mem ht (Submodule.mem_sup_right hk : x - t ∈ T)
      rwa [add_sub_cancel] at this
  have hDc : IsClosed (crSc J G δ h0 hmono 0 '' (T : Set _)) := by
    rw [← isOpen_compl_iff, hcompl]
    exact ContinuousLinearMap.isOpenMap _ hs _ hTc.isOpen_compl
  have he : (LinearMap.range (inegOp J A G δ h0 hmono hP 0).toLinearMap :
      Set ((inegFib J A δ h0 hmono hP) 0)) =
      Subtype.val ⁻¹' (crSc J G δ h0 hmono 0 '' (T : Set _)) := by
    ext w
    exact inegOp_mem_range_iff J A G δ h0 hmono hP w
  rw [he]
  exact hDc.preimage continuous_subtype_val

/-! ## 3. The exact sequence `0 → ker D_L → ker D₀ → ker D_Q → coker D_L → 0` -/

/-- The kernel of `D_Q` on level `0`. -/
abbrev inegKQ : Submodule ℝ ((iokSec J A δ h0 hmono hP) 0) :=
  LinearMap.ker (iokOp J A G δ h0 hmono hP 0).toLinearMap

/-- The kernel of `D_L` on level `0`. -/
abbrev inegKL : Submodule ℝ ((inegSec J A δ h0 hmono hP) 0) :=
  LinearMap.ker (inegOp J A G δ h0 hmono hP 0).toLinearMap

/-- The cokernel of `D_L` on level `0`. -/
abbrev inegCL : Type :=
  (inegFib J A δ h0 hmono hP) 0 ⧸ LinearMap.range (inegOp J A G δ h0 hmono hP 0).toLinearMap

lemma ineg_neg_mem (x : (secSc A δ h0 hmono) 0) :
    -mulLvl A δ h0 hmono hP.smooth 0 x ∈ inegSec0 J A δ h0 hmono hP := by
  rw [mem_inegSec0, map_neg, iok_mulLvl_idem J A δ h0 hmono hP]

/-- `D_Q (ξ − Pξ) = 0` for `ξ` with `D₀ ξ = 0`. -/
lemma ineg_psi_mem (e : inegK0 J A G δ h0 hmono) :
    (⟨e.1 - mulLvl A δ h0 hmono hP.smooth 0 e.1,
      (ScBanach.mem_levelSub (secSc A δ h0 hmono)).2 (iok_sub_mem_sec0 J A δ h0 hmono hP e.1)⟩ :
        (iokSec J A δ h0 hmono hP) 0) ∈ inegKQ J A G δ h0 hmono hP := by
  have he : crSc J G δ h0 hmono 0 e.1 = 0 := e.2
  apply Subtype.ext
  change crSc J G δ h0 hmono 0 (e.1 - mulLvl A δ h0 hmono hP.smooth 0 e.1) -
    iokMulF J A δ h0 hmono hP 0 (crSc J G δ h0 hmono 0
      (e.1 - mulLvl A δ h0 hmono hP.smooth 0 e.1)) = 0
  rw [map_sub, he, zero_sub, map_neg, ← iok_key_sub J A G δ h0 hmono hP e.1, sub_self]

/-- `e ↦ e − Pe`, from the kernel of `D₀` to the kernel of `D_Q`. -/
def inegPsi : inegK0 J A G δ h0 hmono →ₗ[ℝ] inegKQ J A G δ h0 hmono hP where
  toFun e := ⟨_, ineg_psi_mem J A G δ h0 hmono hP e⟩
  map_add' e e' := by
    refine Subtype.ext (Subtype.ext ?_)
    change (e.1 + e'.1) - mulLvl A δ h0 hmono hP.smooth 0 (e.1 + e'.1) =
      (e.1 - mulLvl A δ h0 hmono hP.smooth 0 e.1) + (e'.1 - mulLvl A δ h0 hmono hP.smooth 0 e'.1)
    rw [map_add]; abel
  map_smul' c e := by
    refine Subtype.ext (Subtype.ext ?_)
    change c • e.1 - mulLvl A δ h0 hmono hP.smooth 0 (c • e.1) =
      c • (e.1 - mulLvl A δ h0 hmono hP.smooth 0 e.1)
    rw [map_smul, smul_sub]

lemma inegPsi_val (e : inegK0 J A G δ h0 hmono) :
    (inegPsi J A G δ h0 hmono hP e).1.1 = e.1 - mulLvl A δ h0 hmono hP.smooth 0 e.1 := rfl

/-- `D₀ ξ` has values in `im P` for `ξ` in the kernel of `D_Q`. -/
lemma ineg_iota_mem (b : inegKQ J A G δ h0 hmono hP) :
    crSc J G δ h0 hmono 0 b.1.1 ∈ inegFib0 J A δ h0 hmono hP := by
  have h : (iokOp J A G δ h0 hmono hP 0 b.1).1 = 0 := congrArg Subtype.val b.2
  rw [iokOp_val, sub_eq_zero] at h
  exact (mem_inegFib0 J A δ h0 hmono hP).2 h.symm

/-- `ξ ↦ D₀ ξ`, from the kernel of `D_Q` to the forms with values in `im P`. -/
def inegIota : inegKQ J A G δ h0 hmono hP →ₗ[ℝ] (inegFib J A δ h0 hmono hP) 0 where
  toFun b := ⟨crSc J G δ h0 hmono 0 b.1.1,
    (ScBanach.mem_levelSub (fibSc J A δ h0 hmono)).2 (ineg_iota_mem J A G δ h0 hmono hP b)⟩
  map_add' b b' := Subtype.ext (map_add (crSc J G δ h0 hmono 0) b.1.1 b'.1.1)
  map_smul' c b := Subtype.ext (map_smul (crSc J G δ h0 hmono 0) c b.1.1)

/-- **The connecting map** `ker D_Q → coker D_L`, `ξ ↦ [D₀ ξ]`. -/
def inegPhi : inegKQ J A G δ h0 hmono hP →ₗ[ℝ] inegCL J A G δ h0 hmono hP :=
  (LinearMap.range (inegOp J A G δ h0 hmono hP 0).toLinearMap).mkQ ∘ₗ inegIota J A G δ h0 hmono hP

/-- **The connecting map is onto** (`0 < δ₀`): `η = D₀ x` gives `[η] = [D₀(x − Px)]`. -/
theorem inegPhi_surjective (hδ : 0 < δ 0) : Surjective (inegPhi J A G δ h0 hmono hP) := by
  intro c
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨x, hx⟩ := crSc_surjective J G δ h0 hmono hδ 0 w.1
  have hw : iokMulF J A δ h0 hmono hP 0 w.1 = w.1 :=
    (mem_inegFib0 J A δ h0 hmono hP).1 w.2
  have hk := iok_key_sub J A G δ h0 hmono hP x
  set b : (iokSec J A δ h0 hmono hP) 0 := ⟨x - mulLvl A δ h0 hmono hP.smooth 0 x,
    (ScBanach.mem_levelSub (secSc A δ h0 hmono)).2 (iok_sub_mem_sec0 J A δ h0 hmono hP x)⟩
  have hb : b ∈ inegKQ J A G δ h0 hmono hP := by
    apply Subtype.ext
    change crSc J G δ h0 hmono 0 (x - mulLvl A δ h0 hmono hP.smooth 0 x) -
      iokMulF J A δ h0 hmono hP 0 (crSc J G δ h0 hmono 0
        (x - mulLvl A δ h0 hmono hP.smooth 0 x)) = 0
    rw [map_sub, map_sub, hx, hw, ← hk, sub_self]
  refine ⟨⟨b, hb⟩, ?_⟩
  change Submodule.Quotient.mk (inegIota J A G δ h0 hmono hP ⟨b, hb⟩) = Submodule.Quotient.mk w
  rw [Submodule.Quotient.eq]
  refine ⟨⟨-mulLvl A δ h0 hmono hP.smooth 0 x, (ScBanach.mem_levelSub (secSc A δ h0 hmono)).2
    (ineg_neg_mem J A δ h0 hmono hP x)⟩, Subtype.ext ?_⟩
  change crSc J G δ h0 hmono 0 (-mulLvl A δ h0 hmono hP.smooth 0 x) =
    crSc J G δ h0 hmono 0 (x - mulLvl A δ h0 hmono hP.smooth 0 x) - w.1
  rw [map_neg, map_sub, hx]
  abel

/-- **Exactness at `ker D_Q`**: the kernel of the connecting map is the image of `e ↦ e − Pe`. -/
theorem inegPhi_ker : LinearMap.ker (inegPhi J A G δ h0 hmono hP) =
    LinearMap.range (inegPsi J A G δ h0 hmono hP) := by
  ext b
  constructor
  · intro hb
    have hb' : inegIota J A G δ h0 hmono hP b ∈
        LinearMap.range (inegOp J A G δ h0 hmono hP 0).toLinearMap :=
      (Submodule.Quotient.mk_eq_zero _).1 hb
    obtain ⟨l, hl⟩ := hb'
    have hl' : crSc J G δ h0 hmono 0 l.1 = crSc J G δ h0 hmono 0 b.1.1 :=
      congrArg Subtype.val hl
    have hlP : mulLvl A δ h0 hmono hP.smooth 0 l.1 = l.1 :=
      (mem_inegSec0 J A δ h0 hmono hP).1 l.2
    have hbP : mulLvl A δ h0 hmono hP.smooth 0 b.1.1 = 0 := b.1.2
    have hk : b.1.1 - l.1 ∈ inegK0 J A G δ h0 hmono := by
      change crSc J G δ h0 hmono 0 (b.1.1 - l.1) = 0
      rw [map_sub, hl', sub_self]
    refine ⟨⟨_, hk⟩, Subtype.ext (Subtype.ext ?_)⟩
    rw [inegPsi_val]
    change b.1.1 - l.1 - mulLvl A δ h0 hmono hP.smooth 0 (b.1.1 - l.1) = b.1.1
    rw [map_sub, hlP, hbP]
    abel
  · rintro ⟨e, rfl⟩
    have he : crSc J G δ h0 hmono 0 e.1 = 0 := e.2
    refine (Submodule.Quotient.mk_eq_zero _).2 ⟨⟨-mulLvl A δ h0 hmono hP.smooth 0 e.1,
      (ScBanach.mem_levelSub (secSc A δ h0 hmono)).2 (ineg_neg_mem J A δ h0 hmono hP e.1)⟩,
      Subtype.ext ?_⟩
    change crSc J G δ h0 hmono 0 (-mulLvl A δ h0 hmono hP.smooth 0 e.1) =
      crSc J G δ h0 hmono 0 (e.1 - mulLvl A δ h0 hmono hP.smooth 0 e.1)
    rw [map_neg, map_sub, he, zero_sub]

/-- The kernel of `D_L` inside the kernel of `e ↦ e − Pe`. -/
def inegChi : inegKL J A G δ h0 hmono hP →ₗ[ℝ] LinearMap.ker (inegPsi J A G δ h0 hmono hP) where
  toFun l := ⟨⟨l.1.1, show crSc J G δ h0 hmono 0 l.1.1 = 0 from congrArg Subtype.val l.2⟩, by
    refine Subtype.ext (Subtype.ext ?_)
    change l.1.1 - mulLvl A δ h0 hmono hP.smooth 0 l.1.1 = 0
    rw [(mem_inegSec0 J A δ h0 hmono hP).1 l.1.2, sub_self]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Exactness at `ker D₀`**: the kernel of `e ↦ e − Pe` is the kernel of `D_L`. -/
def inegChiEquiv : inegKL J A G δ h0 hmono hP ≃ₗ[ℝ] LinearMap.ker (inegPsi J A G δ h0 hmono hP) :=
  LinearEquiv.ofBijective (inegChi J A G δ h0 hmono hP)
    ⟨fun l l' h => Subtype.ext (Subtype.ext (congrArg (fun t :
        LinearMap.ker (inegPsi J A G δ h0 hmono hP) => t.1.1) h)),
      fun t => by
        have ht : t.1.1 - mulLvl A δ h0 hmono hP.smooth 0 t.1.1 = 0 :=
          congrArg (fun s : inegKQ J A G δ h0 hmono hP => s.1.1) t.2
        have hm : t.1.1 ∈ inegSec0 J A δ h0 hmono hP :=
          (mem_inegSec0 J A δ h0 hmono hP).2 (sub_eq_zero.1 ht).symm
        refine ⟨⟨⟨t.1.1, (ScBanach.mem_levelSub (secSc A δ h0 hmono)).2 hm⟩,
          Subtype.ext (show crSc J G δ h0 hmono 0 t.1.1 = 0 from t.1.2)⟩, rfl⟩⟩

/-- **The dimension count of the exact sequence** (`0 < δ₀`):
`dim coker D_L + dim E = dim ker D_Q + dim ker D_L`. -/
theorem ineg_finrank_coker (hδ : 0 < δ 0)
    [FiniteDimensional ℝ (inegKQ J A G δ h0 hmono hP)] :
    FiniteDimensional ℝ (inegKL J A G δ h0 hmono hP) ∧
      FiniteDimensional ℝ (inegCL J A G δ h0 hmono hP) ∧
      Module.finrank ℝ (inegCL J A G δ h0 hmono hP) + Module.finrank ℝ E =
        Module.finrank ℝ (inegKQ J A G δ h0 hmono hP) +
          Module.finrank ℝ (inegKL J A G δ h0 hmono hP) := by
  have hKL : FiniteDimensional ℝ (inegKL J A G δ h0 hmono hP) :=
    (inegChiEquiv J A G δ h0 hmono hP).symm.finiteDimensional
  have hs := inegPhi_surjective J A G δ h0 hmono hP hδ
  have hCL : FiniteDimensional ℝ (inegCL J A G δ h0 hmono hP) := Module.Finite.of_surjective _ hs
  refine ⟨hKL, hCL, ?_⟩
  have r1 := LinearMap.finrank_range_add_finrank_ker (inegPsi J A G δ h0 hmono hP)
  have r2 := LinearMap.finrank_range_add_finrank_ker (inegPhi J A G δ h0 hmono hP)
  rw [LinearMap.range_eq_top.2 hs, finrank_top, inegPhi_ker] at r2
  rw [← (inegChiEquiv J A G δ h0 hmono hP).finrank_eq,
    ← (kerCrScEquiv J G δ h0 hmono).finrank_eq] at *
  omega

/-- **`D_L` is sc-Fredholm of index `dim E − dim ker D_Q`** (Memoir Proposition 4.23 (1), (3),
p. 118, for this operator; `0 < δ₀`), as soon as the kernel of `D_Q` on level `0` is
finite-dimensional; every level map `H^{3+m,δ_m} → H^{2+m,δ_m}` is Fredholm of the same index,
and `dim coker D_L + dim E = dim ker D_Q + dim ker D_L`. -/
theorem inegOp_isScFredholm (hδ : 0 < δ 0)
    [FiniteDimensional ℝ (inegKQ J A G δ h0 hmono hP)] :
    IsScFredholm (inegOp J A G δ h0 hmono hP) ∧
      scIndex (inegOp J A G δ h0 hmono hP) =
        (Module.finrank ℝ E : ℤ) - Module.finrank ℝ (inegKQ J A G δ h0 hmono hP) ∧
      (∀ m, (inegOp J A G δ h0 hmono hP m).IsFredholm ∧
        fredholmIndex (inegOp J A G δ h0 hmono hP m) =
          (Module.finrank ℝ E : ℤ) - Module.finrank ℝ (inegKQ J A G δ h0 hmono hP)) ∧
      Module.finrank ℝ (inegCL J A G δ h0 hmono hP) + Module.finrank ℝ E =
        Module.finrank ℝ (inegKQ J A G δ h0 hmono hP) +
          Module.finrank ℝ (inegKL J A G δ h0 hmono hP) := by
  obtain ⟨hKL, hCL, hdim⟩ := ineg_finrank_coker J A G δ h0 hmono hP hδ
  have hF : (inegOp J A G δ h0 hmono hP 0).IsFredholm :=
    isFredholm_of_banach _ hKL (inegOp_isClosed_range J A G δ h0 hmono hP hδ) hCL
  have hind : scIndex (inegOp J A G δ h0 hmono hP) =
      (Module.finrank ℝ E : ℤ) - Module.finrank ℝ (inegKQ J A G δ h0 hmono hP) := by
    change (Module.finrank ℝ (inegKL J A G δ h0 hmono hP) : ℤ) -
      Module.finrank ℝ (inegCL J A G δ h0 hmono hP) = _
    omega
  obtain ⟨h1, h2⟩ := isScFredholm_of_isRegularizing_index hF
    (inegOp_isRegularizing J A G δ h0 hmono hP hδ)
  refine ⟨h1, hind, fun m => ⟨(h2 m).1, ?_⟩, hdim⟩
  rw [(h2 m).2, ← scIndex_eq_fredholmIndex, hind]

/-- **The indices of the subbundle and of the quotient add up to that of the trivial bundle**:
`ind D_L + ind D_Q = ind D₀ = dim E` (`0 < δ₀`, `ker D_Q` finite-dimensional). -/
theorem inegOp_add_iokOp (hδ : 0 < δ 0)
    [FiniteDimensional ℝ (inegKQ J A G δ h0 hmono hP)] :
    scIndex (inegOp J A G δ h0 hmono hP) + scIndex (iokOp J A G δ h0 hmono hP) =
      scIndex (crSc J G δ h0 hmono) := by
  rw [(inegOp_isScFredholm J A G δ h0 hmono hP hδ).2.1,
    (iokOp_isScFredholm J A G δ h0 hmono hP hδ).2.1, scIndex_crSc J G δ h0 hmono hδ]
  ring

end Fredholm

end GWMemoir
