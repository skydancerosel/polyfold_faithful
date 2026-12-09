import GWMemoir.Torus4ZB3
import GWMemoir.Torus4CR
import GWMemoir.Torus4NodeFillZeros
import GWMemoir.Torus4Final2

/-!
# The strong bundle `W → Z_{0,4}(T^{2n})` over all charts, the fibre representation, `CRProps`,
Theorem 1.11 and the index `2n + 2`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.10, Proposition
3.39 (pp. 91–98), Theorem 1.11 (p. 8), Theorem 4.6 (p. 101), Propositions 4.7, 4.23, 4.25
(pp. 102–121), for `Z_{0,4}(T^{2n})` covered by the smooth chart `Λ₀ × E₀ / Λ'` and the nodal
charts of the three splittings (`t4gZPsi`), through the construction of `GWMemoir.Torus4ZB1`,
`GWMemoir.Torus4ZB2`, `GWMemoir.Torus4ZB3`.

* On the smooth chart the bundle data is `cpData` (fibre `F₀`, `GWMemoir.TorusBundle`) and the
  section is `(κ, [ξ]) ↦ Dξ` (`torus4CR`); on a nodal chart the bundle data is `t4nbData` (fibre
  `{ξ ∈ F | ρ_a ξ = ξ}`) and the section is `fGlue`.
* The only input beyond the charts is **`T4zBTrans`**: fibre maps `T_{ij}(x, y)` between the
  fibres of the charts at isomorphic objects, forming a cocycle (`MBCocycle`), sc-smooth strong
  bundle maps on the transition sets which are local strong bundle isomorphisms (`MBTrans`),
  carrying the sections `Dξ` and `fGlue` to each other.  Over `a ≠ 0` this is the fibre part of
  the chart map of `T4gNodeSmSc`.
* The zeros: `Dξ = 0` exactly when `π ∘ ξ_x` is `J₀`-holomorphic (`torus_isFormRep_dbar`,
  using continuity of `∂̄_J` for the converse), and `fGlue = 0` exactly at the `J₀`-holomorphic
  glued maps (`t4n_zeros_torus`, `t4n_fillZerosSa`).

## What is formalized

* `t4zbΨ`, `t4zbF`, `t4zbD`, `t4zbG`, the hypothesis **`T4zBTrans`**.
* **`t4zbV`**, **`t4zbFb`**, **`t4zb_proposition_3_39`** (Proposition 3.39 / Theorem 1.10 on `Z`),
  **`t4zbCover`**.
* **`t4zbFibRep`**, `t4zbFibRep_dbarInDom`; **`t4zb_crProps`**, **`memoir_theorem_1_11_torus4_zb`**,
  **`torus4_zb_index_4_6`** (index `2n + 2`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction
open Neck (isCutoff_stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Z

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos c i)
    (t4gZPsi L hsq hskew As δs h0s hmonos c j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos c) (gwTransitionData (t4g_theorem_3_13
    (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed t4g_pointFinite))

local notation "JT" => torusJ L J₀ hsq
local notation "JN" => torus4NodeJ J₀ hsq
local notation "ZG" => gwGCT (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c)
  (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed t4g_pointFinite
  h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos c _)
local notation "SZ" => gwPolyfoldConstruction (t4gZ_hasClassUniformizers L hsq hskew As δs h0s
  hmonos c) (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed
  t4g_pointFinite h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos c _)
local notation "HM" => gwMetrizable (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c)
  (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed t4g_pointFinite
  h322 (t4gZ_theorem_1_6_sc L hsq hskew As δs h0s hmonos c _)

/-! ### 1. The charts as local uniformizers of `Z` -/

/-- A point of each chart. -/
def t4zbPt : ∀ i, (t4gZPsi L hsq hskew As δs h0s hmonos c i).O
  | none => (Classical.arbitrary _, ULift.up 0)
  | some (_, j) => ULift.up (saQCore0 (c j).q JN (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG
      isCutoff_stdCutoff)

theorem t4zb_mem (i : Option (Fin 3 × Fin N)) :
    t4gZPsi L hsq hskew As δs h0s hmonos c i ∈ (t4gZUC L hsq hskew As δs h0s hmonos c).F
      ((t4gZPsi L hsq hskew As δs h0s hmonos c i).obj (t4zbPt L hsq hskew As δs h0s hmonos c i)) :=
  ⟨i, rfl, _, rfl⟩

/-- **The chart `Ψ_i` as a local uniformizer of `Z`** (Theorem 19.2.2 (3)). -/
abbrev t4zbΨ (i : Option (Fin 3 × Fin N)) : (ZG).LocalUniformizer :=
  toLocalUniformizer (HM) (t4zb_mem L hsq hskew As δs h0s hmonos c i)

theorem t4zb_hcov : ∀ α : (ZG).Obj, ∃ i x, (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 i).obj x =
    α :=
  fun α => let ⟨i, x, _, hx⟩ := t4f_exists_chart L hsq hskew As δs h0s hmonos c α; ⟨i, x, hx⟩

theorem t4zb_hG : ∀ i, Subsingleton (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 i).G :=
  t4g_hG L hsq hskew As δs h0s hmonos c

theorem t4zb_memS : ∀ i, ∃ α, t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 i ∈ (SZ).F α :=
  fun i => ⟨_, toLocalUniformizer_mem (HM) (t4zb_mem L hsq hskew As δs h0s hmonos c i)⟩

/-! ### 2. The bundle data on the charts -/

/-- The fibre spaces: `F₀` on the smooth chart, `F` (forms on `S² ⊔ S²`) on a nodal chart. -/
abbrev t4zbF : Option (Fin 3 × Fin N) → Type 1
  | none => cpFF (fibSc JT As δs h0s hmonos)
  | some (_, j) => ULift.{1} (fibScN JN (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG 0)

instance t4zbF_nag : ∀ i, NormedAddCommGroup (t4zbF L hsq As δs h0s hmonos c i)
  | none => inferInstanceAs (NormedAddCommGroup (cpFF (fibSc JT As δs h0s hmonos)))
  | some (_, j) => inferInstanceAs (NormedAddCommGroup (ULift.{1} (fibScN JN (c j).hsm (c j).G
      nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
      nodeWeights_spec.1 (c j).hG 0)))

instance t4zbF_ns : ∀ i, NormedSpace ℝ (t4zbF L hsq As δs h0s hmonos c i)
  | none => inferInstanceAs (NormedSpace ℝ (cpFF (fibSc JT As δs h0s hmonos)))
  | some (_, j) => inferInstanceAs (NormedSpace ℝ (ULift.{1} (fibScN JN (c j).hsm (c j).G
      nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
      nodeWeights_spec.1 (c j).hG 0)))

instance t4zbF_cs : ∀ i, CompleteSpace (t4zbF L hsq As δs h0s hmonos c i)
  | none => inferInstanceAs (CompleteSpace (cpFF (fibSc JT As δs h0s hmonos)))
  | some (_, j) => inferInstanceAs (CompleteSpace (ULift.{1} (fibScN JN (c j).hsm (c j).G
      nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
      nodeWeights_spec.1 (c j).hG 0)))

/-- **The bundle data on the charts**: `cpData` (fibre `F₀`) on the smooth chart, `ι*K` (fibre
`{ξ ∈ F | ρ_a ξ = ξ}`) on a nodal chart. -/
def t4zbD : ∀ i, GwIsoBunData (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 i).toUniformizer
    (t4zbF L hsq As δs h0s hmonos c i)
  | none => cpData _ (secSc As δs h0s hmonos) (fibSc JT As δs h0s hmonos)
  | some (_, j) => t4nbData (c j).q JN (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG _ (t4nbι (c
      j).q JN (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG)
      (t4nbι_isScSmoothMap (c j).q JN (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG) fun _ _ =>
          rfl

theorem t4zb_memL (s : Fin 3) (j : Fin N)
    (x : (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 (some (s, j))).O) :
    (ULift.up (fGlue JN (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c
        j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG (ULift.down x).1) : t4zbF L hsq As δs
        h0s hmonos c (some (s, j))) ∈
      (t4zbD L hsq hskew As δs h0s hmonos c hL h322 (some (s, j))).rep.L x :=
  (t4nbData_mem_L (c j).q JN (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG _ _
      (t4nbι_isScSmoothMap (c j).q JN (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le
      nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG) (fun _ _ =>
      rfl) _ _).2
    (saFLvl_fGlue_of_mem_saO JN (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG _
        (t4nb_mem_saO (c j).q JN (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG _))

/-- **The Cauchy–Riemann section on the charts**: `(κ, [ξ]) ↦ Dξ` on the smooth chart,
`(a, η) ↦ fGlue(a, η)` on a nodal chart. -/
def t4zbG : ∀ i (x : (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 i).O),
    (t4zbD L hsq hskew As δs h0s hmonos c hL h322 i).rep.L x
  | none, x => ⟨ULift.up (torus4CR L JT Gs δs h0s hmonos x), Submodule.mem_top⟩
  | some (s, j), x => ⟨_, t4zb_memL L hsq hskew As δs h0s hmonos c hL h322 s j x⟩

/-- **The bundle transitions of `W → Z`** (memoir Proposition 3.39, p. 98; over `a ≠ 0` the fibre
part of the chart map of `T4gNodeSmSc`): there are topological linear isomorphisms
`T_{ij}(x, y) : L_i(x) → L_j(y)` between the fibres of the charts at isomorphic objects
`Ψ_i(x) ≅ Ψ_j(y)`, forming a cocycle (`MBCocycle`), such that on every transition set the induced
map `(φ, k) ↦ lift_{t φ}(T(ι k))` is an sc-smooth strong bundle map covering `t` and a local
strong bundle isomorphism (`MBTrans`), and such that `T` carries the Cauchy–Riemann section of
one chart to that of the other: `T_{ij}(x, y)(g_i x) = g_j y`. -/
def T4zBTrans : Prop :=
  ∃ T : MBCocycle (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322)
      (t4zbD L hsq hskew As δs h0s hmonos c hL h322),
    MBTrans T (SZ) (t4zb_memS L hsq hskew As δs h0s hmonos c hL h322) ∧
      ∀ i j x y, MBRel (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322) i x j y →
        T.T i j x y (t4zbG L hsq hskew As Gs δs h0s hmonos c hL h322 i x) =
          t4zbG L hsq hskew As Gs δs h0s hmonos c hL h322 j y

/-! ### 3. The zeros of the sections -/

/-- The label `L(α) = α` on `Z_{0,4}(T^{2n})`. -/
abbrev t4zbLabel : StableMapLabel (torusOmega L J₀ hsq hskew) 4 3 (nodeWeights 0)
    (t4gZCat L hsq hskew As δs h0s hmonos c) :=
  subLabel _ _

theorem t4zb_hz0 : ∀ i x, ((t4zbLabel L hsq hskew As δs h0s hmonos c).obj
    ((t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 i).obj x)).dbar JT = 0 →
      t4zbG L hsq hskew As Gs δs h0s hmonos c hL h322 i x = 0 := by
  rintro (_ | ⟨s, j⟩) x h
  · obtain ⟨κ, ⟨w⟩⟩ := x
    induction w using QuotientAddGroup.induction_on with | H ξ => ?_
    set a := torus4Obj (Λ₀ := torus4ΛStd) (hΛ := torus4ΛStd_spec) (L := L) (hsq := hsq)
      (hskew := hskew) (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) (d := nodeWeights 0) κ ξ
    have e1 : t4CastInv a (a.1.dbar JT) = sphere3.dbar JT (torusPi L ∘ torusEta ξ) :=
      t4CastInv_mk κ ξ a.2 _
    have h' : a.1.dbar JT = 0 := h
    rw [h', map_zero] at e1
    have hr := torus_isFormRep_dbar L hsq Gs ξ
    rw [← e1] at hr
    have hc := hr.unique isFormRep_zero
    refine Subtype.ext (ULift.ext _ _ ?_)
    exact Subtype.ext hc
  · exact Subtype.ext (ULift.ext _ _ (((t4n_zeros_torus L J₀ hsq (torusOmega L J₀ hsq hskew) (c j).q
      (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA
          nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG (c j).h1 (t4n_fillZerosSa L J₀ hsq
          (torusOmega L J₀ hsq hskew) (c j).q (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le
          nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG (c j).h1))
      x.down).1 h))

theorem t4zb_hz1 : ∀ i x, t4zbG L hsq hskew As Gs δs h0s hmonos c hL h322 i x = 0 →
    IsContForm ((t4zbLabel L hsq hskew As δs h0s hmonos c).obj
      ((t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 i).obj x)).u
      (((t4zbLabel L hsq hskew As δs h0s hmonos c).obj
        ((t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 i).obj x)).dbar JT) →
    ((t4zbLabel L hsq hskew As δs h0s hmonos c).obj
      ((t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 i).obj x)).dbar JT = 0 := by
  rintro (_ | ⟨s, j⟩) x hg hc
  · obtain ⟨κ, ⟨w⟩⟩ := x
    induction w using QuotientAddGroup.induction_on with | H ξ => ?_
    set a := torus4Obj (Λ₀ := torus4ΛStd) (hΛ := torus4ΛStd_spec) (L := L) (hsq := hsq)
      (hskew := hskew) (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) (d := nodeWeights 0) κ ξ
    have e1 : t4CastInv a (a.1.dbar JT) = sphere3.dbar JT (torusPi L ∘ torusEta ξ) :=
      t4CastInv_mk κ ξ a.2 _
    have h2 : crSc JT Gs δs h0s hmonos 0 ξ = 0 := congrArg (fun v => (Subtype.val v).down) hg
    have hr := torus_isFormRep_dbar L hsq Gs ξ
    rw [h2] at hr
    have hc' := t4CastInv_isContForm a (a.1.dbar JT) hc
    rw [e1] at hc'
    have hz := IsFormRep.eq_zero rfl hc' hr
    rw [← e1] at hz
    exact t4CastInv_injective a (hz.trans (map_zero _).symm)
  · exact ((t4n_zeros_torus L J₀ hsq (torusOmega L J₀ hsq hskew) (c j).q (c j).hsm (c j).G
      nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
      nodeWeights_spec.1 (c j).hG (c j).h1
      (t4n_fillZerosSa L J₀ hsq (torusOmega L J₀ hsq hskew) (c j).q (c j).hsm (c j).G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
          nodeWeights_spec.1 (c j).hG (c j).h1) x.down).2
      (congrArg (fun v => (Subtype.val v).down) hg))

/-! ### 4. The sections on the charts -/

theorem t4zb_sec_none :
    (fun z => (t4zbD L hsq hskew As δs h0s hmonos c hL h322 none).lift z
      (t4zbG L hsq hskew As Gs δs h0s hmonos c hL h322 none z)) =
    cpSec (t4gZPsi L hsq hskew As δs h0s hmonos c none) (secSc As δs h0s hmonos)
      (fibSc JT As δs h0s hmonos) (torus4CR L JT Gs δs h0s hmonos) := by
  funext z
  exact (t4zbD L hsq hskew As δs h0s hmonos c hL h322 none).ext
    ((t4zbD L hsq hskew As δs h0s hmonos c hL h322 none).p_lift z _)
    ((t4zbD L hsq hskew As δs h0s hmonos c hL h322 none).ι_lift z _)

theorem t4zb_sec_some (s : Fin 3) (j : Fin N) :
    (fun z => (t4zbD L hsq hskew As δs h0s hmonos c hL h322 (some (s, j))).lift z
      (t4zbG L hsq hskew As Gs δs h0s hmonos c hL h322 (some (s, j)) z)) =
    t4nfSec (c j).q JN (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c
        j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG := by
  funext z
  refine (t4zbD L hsq hskew As δs h0s hmonos c hL h322 (some (s, j))).ext
    ((t4zbD L hsq hskew As δs h0s hmonos c hL h322 (some (s, j))).p_lift z _)
    (((t4zbD L hsq hskew As δs h0s hmonos c hL h322 (some (s, j))).ι_lift z _).trans
      (ULift.ext _ _ ?_))
  change fGlue JN (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG z.down.1 = ((saSec JN (c j).hsm (c j).G
      nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
      nodeWeights_spec.1 (c j).hG (t4nbι (c j).q JN (c j).hsm (c j).G nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c
      j).hG z) :
    linFamDom (secScN JN (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c
        j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG) 0 × fibScN JN (c j).hsm (c j).G
        nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
        nodeWeights_spec.1 (c j).hG 0)).2
  rw [saSec_val]
  rfl

variable (hδs : 0 < δs 0)

include hδs in
theorem t4zb_h47 : ∀ i, Prop_4_7_section (t4zbD L hsq hskew As δs h0s hmonos c hL h322 i).B
    fun z => (t4zbD L hsq hskew As δs h0s hmonos c hL h322 i).lift z
      (t4zbG L hsq hskew As Gs δs h0s hmonos c hL h322 i z)
  | none => by
    rw [t4zb_sec_none]
    exact torus4CR_prop_4_7 torus4ΛStd torus4ΛStd_spec L hsq hskew JT As Gs δs h0s hmonos
      (nodeWeights 0) hδs
  | some (s, j) => by
    rw [t4zb_sec_some]
    exact t4nf_prop_4_7_section (c j).q JN (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG

include hδs in
theorem t4zb_hch : ∀ i, ∀ x ∈ (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 i).P.smoothSet,
    ChartProps (B := (t4zbD L hsq hskew As δs h0s hmonos c hL h322 i).B)
      (fun z => (t4zbD L hsq hskew As δs h0s hmonos c hL h322 i).lift z
        (t4zbG L hsq hskew As Gs δs h0s hmonos c hL h322 i z)) x
  | none, x, hx => by
    rw [t4zb_sec_none]
    exact torus4CR_chartProps torus4ΛStd torus4ΛStd_spec L hsq hskew JT As Gs δs h0s hmonos
      (nodeWeights 0) hδs x hx
  | some (s, j), x, hx => by
    rw [t4zb_sec_some]
    exact t4nf_chartProps (c j).q JN (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG x hx

include hδs in
theorem t4zb_hfi : ∀ i, ∀ x ∈ (t4zbΨ L hsq hskew As δs h0s hmonos c hL h322 i).P.smoothSet,
    Index46FFillerIndex (t4zbD L hsq hskew As δs h0s hmonos c hL h322 i).B
      (fun z => (t4zbD L hsq hskew As δs h0s hmonos c hL h322 i).lift z
        (t4zbG L hsq hskew As Gs δs h0s hmonos c hL h322 i z)) x (Module.finrank ℝ E + 2)
  | none, x, hx => by
    rw [t4zb_sec_none]
    exact torus4CR_fillerIndex torus4ΛStd torus4ΛStd_spec L hsq hskew JT As Gs δs h0s hmonos
      (nodeWeights 0) hδs x hx
  | some (s, j), x, hx => by
    rw [t4zb_sec_some]
    exact t4nf_fillerIndex (c j).q JN (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG x hx

end Z

end GWMemoir
