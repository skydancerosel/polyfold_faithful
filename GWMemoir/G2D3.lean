import GWMemoir.G2D2

/-!
# The bundle data of a pull-back of `K_D → D` over a uniformizer

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (p. 96), read through the
2021 book, Definitions 8.10 and 17.7.1.

Let `Φ : G ⋉ O → C` be a uniformizer, `a : O → D` an sc-smooth map with `a(g q) = a(q)`, and `S_g`,
`g ∈ G`, sc-operators of `X` which form an action of `G` and map `P_{a(q)}(X)` into itself.

* `G2dBd`: these data; **`G2dBd.data`**: the bundle data `GwIsoBunData` with total space
  `{(q, ξ) : P_{a(q)} ξ = ξ}`, fibres `L(q) = P_{a(q)}(X₀)` and `g ∗ (q, ξ) = (g q, S_g ξ)`.
* `G2dBd.data_ι`: the coordinate `ξ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Polyfold.GCT BasicConstruction

noncomputable section

namespace GWMemoir

open Neck

section Data

variable {C : GroupoidalCategory.{1}} (Ψ : C.Uniformizer) (Φ : GwIsoFormFam)

/-- **A map `a : O → D` and an action of `G` on `X`** which preserves the fibres `P_{a(q)}(X)`. -/
structure G2dBd where
  /-- The map to the disc of parameters. -/
  a : Ψ.O → ULift.{1} (gwIsoFB_D Φ)
  a_smooth : Ψ.P.IsScSmoothMap (gwIsoFB_PD Φ) a
  a_smul : ∀ (g : Ψ.G) (q : Ψ.O), a (g • q) = a q
  /-- The action on `X`. -/
  act : Ψ.G → ScOperator Φ.X Φ.X
  act_one : ∀ ξ, act 1 0 ξ = ξ
  act_mul : ∀ g h ξ, act (g * h) 0 ξ = act g 0 (act h 0 ξ)
  act_mem : ∀ (g : Ψ.G) (q : Ψ.O), ∀ ξ ∈ gwIsoFB_L Φ (a q).down.1,
    act g 0 ξ ∈ gwIsoFB_L Φ (a q).down.1

namespace G2dBd

variable {Ψ Φ} (R : G2dBd Ψ Φ)

instance paracompact : ParacompactSpace (g2dK Φ R.a) := g2dK_paracompact Φ Ψ.P R.a

/-- The fibres and the action on `F = ULift X₀`. -/
def rep : GwIsoBunRep Ψ (gwIsoFB_F Φ) where
  L q := gwIsoFB_LU Φ (R.a q).down.1
  isClosed_L _ := (gwIsoFB_isClosed_L Φ _).preimage ContinuousLinearEquiv.ulift.continuous
  act g := ((ContinuousLinearEquiv.ulift.symm : Φ.X 0 ≃L[ℝ] gwIsoFB_F Φ) :
      Φ.X 0 →L[ℝ] gwIsoFB_F Φ).comp ((R.act g 0).comp
    ((ContinuousLinearEquiv.ulift : gwIsoFB_F Φ ≃L[ℝ] Φ.X 0) : gwIsoFB_F Φ →L[ℝ] Φ.X 0))
  act_one v := congrArg ULift.up (R.act_one v.down)
  act_mul g h v := congrArg ULift.up (R.act_mul g h v.down)
  act_mem g q v hv := by
    rw [R.a_smul]
    exact R.act_mem g q v.down hv

/-- The fibre over `q` is `P_{a(q)}(X)`, by the coordinate `ξ`. -/
def fib (a : Ψ.O → ULift.{1} (gwIsoFB_D Φ)) (q : Ψ.O) :
    (g2dp Φ a ⁻¹' {q}) ≃L[ℝ] gwIsoFB_L Φ (a q).down.1 :=
  (pullbackFiberCLE q).trans (gwIsoFB_fibCLE Φ (a q))

lemma fib_val (a : Ψ.O → ULift.{1} (gwIsoFB_D Φ)) (q : Ψ.O) (v : g2dp Φ a ⁻¹' {q}) :
    (fib a q v : Φ.X 0) = g2dx Φ v.1 := rfl

lemma act_mem' (g : Ψ.G) (k : g2dK Φ R.a) :
    R.act g 0 (g2dx Φ k) ∈ gwIsoFB_L Φ (R.a (g • g2dp Φ R.a k)).down.1 := by
  rw [R.a_smul]
  exact R.act_mem g _ _ (g2dx_mem Φ k)

/-- **`g ∗ (q, ξ) = (g q, S_g ξ)`.** -/
@[reducible] def mulAction : MulAction Ψ.G (g2dK Φ R.a) where
  smul g k := g2dMk Φ (g • g2dp Φ R.a k) (R.act g 0 (g2dx Φ k)) (R.act_mem' g k)
  one_smul _ := g2dK_ext Φ (one_smul _ _) (R.act_one _)
  mul_smul g h _ := g2dK_ext Φ (mul_smul _ _ _) (R.act_mul g h _)

lemma smul_eq_map (g : Ψ.G) : (letI := R.mulAction; fun k : g2dK Φ R.a => g • k) =
    g2dMap R.a R.a (fun q => g • q) fun _ => R.act g := by
  funext k
  refine g2dK_ext Φ (g2dMap_p k).symm ?_
  exact (g2dMap_x (a := R.a) (a' := R.a) (f := fun q => g • q) (T := fun _ => R.act g)
    (R.act_mem' g k)).symm

/-- **`G` acts by strong bundle maps.** -/
theorem isStrongBundleMap_smul (g : Ψ.G) : letI := R.mulAction
    (g2dB Φ R.a_smooth).IsStrongBundleMap (g2dB Φ R.a_smooth) (fun q => g • q)
      fun k : g2dK Φ R.a => g • k := by
  let _ := R.mulAction
  obtain ⟨h0, h1⟩ := g2dMap_smooth (Φ := Φ) R.a_smooth R.a_smooth (U := univ)
    (f := fun q => g • q) (T := fun _ => R.act g) (Ψ.smooth_smul g) (b := fun _ => 0)
    (g2d_smooth_const Ψ.P 0)
    isOpen_univ (mapsTo_univ _ _) (S := fun _ => R.act g)
    (g1za_smooth_of_fam isOpen_univ fun n => isScFam_const n _ _) (fun _ _ => rfl)
    fun q _ ξ hξ => by rw [R.a_smul]; exact R.act_mem g q ξ hξ
  have e := R.smul_eq_map g
  have hm : MapsTo (fun k : g2dK Φ R.a => g • k) (g2dB Φ R.a_smooth).oneSet
      (g2dB Φ R.a_smooth).oneSet := by
    rw [e]; exact g2dMap_oneSet _ _
  refine ⟨fun _ => rfl, fun q => ⟨fun v w => ?_, fun r v => ?_⟩, ?_, hm, ?_⟩
  · refine (fib R.a (g • q)).injective (Subtype.ext ?_)
    rw [map_add]
    refine Eq.trans ?_ (map_add (R.act g 0) (g2dx Φ v.1) (g2dx Φ w.1))
    exact congrArg (R.act g 0) (congrArg Subtype.val (map_add (fib R.a q) v w))
  · refine (fib R.a (g • q)).injective (Subtype.ext ?_)
    rw [map_smul]
    refine Eq.trans ?_ (map_smul (R.act g 0) r (g2dx Φ v.1))
    exact congrArg (R.act g 0) (congrArg Subtype.val (map_smul (fib R.a q) r v))
  · rw [e]; exact h0
  · refine MPolyfold.IsScSmoothOn.congr h1 fun u _ => (g2dB Φ R.a_smooth).oneVal_injective ?_
    exact (congrFun e _).symm

/-- **The bundle data**: total space `{(q, ξ) : P_{a(q)} ξ = ξ}`, `L(q) = P_{a(q)}(X₀)`,
`g ∗ (q, ξ) = (g q, S_g ξ)`. -/
def data : GwIsoBunData Ψ (gwIsoFB_F Φ) where
  rep := R.rep
  K := g2dK Φ R.a
  p := g2dp Φ R.a
  B := g2dB Φ R.a_smooth
  actK := R.mulAction
  p_smul _ _ := rfl
  isStrongBundleMap_smul := R.isStrongBundleMap_smul
  fiber q := (fib R.a q).trans (gwIsoFB_upCLE Φ (R.a q).down.1)
  fiber_smul _ _ := rfl

lemma data_L (q : Ψ.O) : R.data.rep.L q = gwIsoFB_LU Φ (R.a q).down.1 := rfl

lemma data_act (g : Ψ.G) (v : gwIsoFB_F Φ) :
    R.data.rep.act g v = ULift.up (R.act g 0 v.down) := rfl

/-- The coordinate of `GwIsoBunData` is `ξ`. -/
lemma data_ι (k : g2dK Φ R.a) : R.data.ι k = ULift.up (g2dx Φ k) := rfl

end G2dBd

end Data

end GWMemoir
