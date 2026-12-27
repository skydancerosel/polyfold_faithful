import SFT.Building.FilledNecksVar
import SFT.Building.FilledCoreLevel
import SFT.Building.BuildingShear

/-!
# The filled section in the variables of the patching

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4, §4.5.

The patching of the core and of the necks uses parameters `b` which change the gluing, and variables `(c, x)`.  Here `b = (r, (c^x, c^y)_z, a)`: the parameters of the interfaces, the constants of the interface pairs, and the gluing parameters of
the nodes; `c = ((m, ϑ)_z, n', v, w)`: the phases and twists of the interface pairs, the parameters of the free punctures, the parameters of the complex structure, and the values at the nodes; `x` is a section which vanishes at all ends.

* `varN m b (c, x)`: **the change of variables** to the variables `((n, v), x')` of `srcB`: `n = (c^x, c^y, m, ϑ, n')`, and `x' = Sh_ϑ(x + x₀) - x₀ + w`, with the shears `Sh_ϑ` of the interface necks and a smooth section `x₀` which has near the
  ends of these necks the values of `ũ₀` minus the cylinder.
* `filN m b (c, x)`: the filled section in these variables, after the shears `Sh_{-ϑ}` of the forms.
* `tendsto_varN`: `varN` is continuous at the centre; `varSec`, `rd_varSec_iface`, `rd_varSec_node`: the readings of the point.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

instance fintypePr (X : ChartData δ) : Fintype (Pr X.B) := Fintype.ofFinite _

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

/-! ## 1. The parameters and the variables -/

variable (X) in
/-- **The parameters which change the gluing**: `(r, ((c^x, c^y)_z, a))`. -/
abbrev PV : Type := (Fin X.B.top → ℝ) × ((IfacePair X.B → ℝ × ℝ) × (FloorNode X.B → ℂ))

variable (X) in
/-- The partial quadrant `{r ≥ 0}`. -/
def pvQ : Set (PV X) := {b | ∀ m, 0 ≤ b.1 m}

variable (X) in
/-- The centre. -/
def pv₀ : ↥(pvQ X) := ⟨0, fun _ => le_rfl⟩

/-- The gluing parameters `(r, a)`. -/
def kPV (b : ↥(pvQ X)) : KPar X := ⟨(b.1.1, b.1.2.2), b.2⟩

lemma continuous_kPV : Continuous (kPV (X := X)) :=
  ((continuous_subtype_val.fst).prodMk (continuous_subtype_val.snd.snd)).subtype_mk _

variable (X 𝒜 h) in
/-- **The variables of finite dimension**: `((m, ϑ)_z, (n', (v, w)))`. -/
abbrev CV : Type := (IfacePair X.B → ℝ × ℝ) × ((FreePunct X.B → ℝ × ℝ) × (X.𝓕.DefPar × (mapBundle 𝒜 h).nodVal))

/-- The parameters `n = (c^x, c^y, m, ϑ)_z, n'`. -/
def nB (b : ↥(pvQ X)) (c : CV X 𝒜 h) : NPar X.B := (fun z => ((b.1.2.1 z).1, ((b.1.2.1 z).2, ((c.1 z).1, (c.1 z).2))), c.2.1)

/-- The twists: `ϑ_z` at an interface pair, `0` at a node. -/
def thB (c : CV X 𝒜 h) : Pr X.B → ℝ := Sum.elim (fun z => (c.1 z).2) fun _ => 0

lemma continuous_nB : Continuous fun q : ↥(pvQ X) × CV X 𝒜 h => nB q.1 q.2 := by unfold nB; fun_prop

lemma continuous_thB : Continuous (thB (X := X) (𝒜 := 𝒜) (h := h)) := continuous_pi fun j => by
  cases j with
  | inl z => exact ((continuous_apply z).comp continuous_fst).snd
  | inr e => exact continuous_const

/-! ## 2. The change of variables -/

variable {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))}

variable (𝒜 h) in
/-- The sections which vanish at all ends, on the level `m`. -/
abbrev secF (m : ℕ) : Type := (EndBundle.sec (mapBundle 𝒜 h).isMatched_free 3 (Nat.le_succ 2)) m

variable (M : ∀ j, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 j) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j)) (χ : Pr X.B → ℝ → ℝ) (x₀ : ∀ m, secF 𝒜 h m)

/-- The part `Sh_ϑ(x + x₀) - x₀`. -/
def shF (m : ℕ) (c : CV X 𝒜 h) (x : secF 𝒜 h m) : secF 𝒜 h m :=
  HSub.hSub (α := secF 𝒜 h m) (β := secF 𝒜 h m) ((pairSystem (h := h) 𝒯).secShear M χ (thB c) m (x + x₀ m)) (x₀ m)

/-- The section `x' = Sh_ϑ(x + x₀) - x₀ + w`. -/
def secV (m : ℕ) (c : CV X 𝒜 h) (x : secF 𝒜 h m) : secM 𝒜 h m := splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m (c.2.2.2, shF M χ x₀ m c x)

/-- **The change of variables** `(b, (c, x)) ↦ ((n, v), x')`. -/
def varN (m : ℕ) (b : ↥(pvQ X)) (x : CV X 𝒜 h × secF 𝒜 h m) : (NPar X.B × X.𝓕.DefPar) × secM 𝒜 h m := ((nB b x.1, x.1.2.2.1), secV M χ x₀ m x.1 x.2)

variable {χ} (hχ : ∀ j, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 j).s₀ (χ j))

include hχ in
/-- The shears are continuous in the twist and the section together. -/
theorem continuous_secShear (m : ℕ) : Continuous fun q : (Pr X.B → ℝ) × secF 𝒜 h m => (pairSystem (h := h) 𝒯).secShear M χ q.1 m q.2 := by
  have h1 : ContinuousOn (fun q : (Pr X.B → ℝ) × secF 𝒜 h m => (pairSystem (h := h) 𝒯).secShear M χ q.1 m q.2) (univ ×ˢ univ) := ((pairSystem (h := h) 𝒯).linAction_secShear M hχ).fam 0 m
  rwa [univ_prod_univ, continuousOn_univ] at h1

include hχ in
theorem continuous_varN (m : ℕ) : Continuous fun q : ↥(pvQ X) × (CV X 𝒜 h × secF 𝒜 h m) => varN M χ x₀ m q.1 q.2 := by
  have h1 : Continuous fun q : ↥(pvQ X) × (CV X 𝒜 h × secF 𝒜 h m) => shF M χ x₀ m q.2.1 q.2.2 :=
    ((continuous_secShear M hχ m).comp ((continuous_thB.comp continuous_snd.fst).prodMk (continuous_snd.snd.add continuous_const))).sub continuous_const
  have h2 : Continuous fun q : ↥(pvQ X) × (CV X 𝒜 h × secF 𝒜 h m) => secV M χ x₀ m q.2.1 q.2.2 :=
    ((splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2)) m).continuous.comp (continuous_snd.fst.snd.snd.snd.prodMk h1)
  exact ((continuous_nB.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.fst.snd.snd.fst).prodMk h2

include hχ in
/-- `varN` maps the centre to `0`. -/
theorem varN_zero (m : ℕ) : varN M χ x₀ m (pv₀ X) 0 = 0 := by
  have h1 : thB (0 : CV X 𝒜 h) = 0 := funext fun j => by cases j <;> rfl
  have h2 : shF M χ x₀ m (0 : CV X 𝒜 h) 0 = 0 := by
    refine sub_eq_zero.2 ?_
    rw [h1]
    exact (((pairSystem (h := h) 𝒯).linAction_secShear M hχ).zero m _).trans (zero_add _)
  refine Prod.ext rfl ?_
  change splitNodes (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m (0, shF M χ x₀ m (0 : CV X 𝒜 h) 0) = 0
  rw [h2]; exact map_zero _

/-! ## 3. The filled section -/

variable (Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)) (χ)

/-- **The filled section in the variables `(b, (c, x))`**, on the level `m`, after the shears `Sh_{-ϑ}` of the forms. -/
def filN (f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (m : ℕ) (b : ↥(pvQ X)) (x : CV X 𝒜 h × secF 𝒜 h m) : ((mapBundle 𝒜 h.free).sp 2 le_rfl) m :=
  (pairSystem (h := h) 𝒯).formShear M χ (-thB x.1) m (((mapBundle 𝒜 h).formsFree le_rfl m).symm (filM Φ f m (kPV b) (varN M χ x₀ m b x)))

/-! ## 4. The point of `SecSp` -/

/-- The point of the space of all sections with the variables `(b, (c, x))`. -/
def ptN (m : ℕ) (b : ↥(pvQ X)) (x : CV X 𝒜 h × secF 𝒜 h m) : (SecSp 𝒜 h) 0 := SecSp.cen 𝒜 h X.v₀ + (SecSp 𝒜 h).toBase m (mkM 𝒜 h m (nB b x.1, secV M χ x₀ m x.1 x.2))

/-- The point of `KSrc` is the projection of `ptN`. -/
theorem srcB_varN (m : ℕ) (b : ↥(pvQ X)) (x : CV X 𝒜 h × secF 𝒜 h m) : srcB 𝒜 h Φ m (kPV b) (varN M χ x₀ m b x) = ((b.1.1, b.1.2.2, Φ 0 (ptN M χ x₀ m b x)), x.1.2.2.1) := rfl

/-- An element of the level `m` of `SecSp`, added to the centre: the parameters. -/
lemma par_cen_add (m : ℕ) (p : NPar X.B) (x : secM 𝒜 h m) : SecSp.par (SecSp.cen 𝒜 h X.v₀ + (SecSp 𝒜 h).toBase m (mkM 𝒜 h m (p, x))) = ZSp.par X.v₀ + p :=
  congrArg (ZSp.par X.v₀ + ·) ((congrArg Prod.fst (ScBanach.prod_toBase _ _ m _)).trans (ScBanach.const_toBase _ m _))

/-- An element of the level `m` of `SecSp`, added to the centre: the values. -/
lemma val_cen_add (m : ℕ) (p : NPar X.B) (x : secM 𝒜 h m) (y : (NodedSurface.sigma X.Y).S) :
    SecSp.val (SecSp.cen 𝒜 h X.v₀ + (SecSp 𝒜 h).toBase m (mkM 𝒜 h m (p, x))) y = sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) m y x := by
  have h1 : SecSp.sect (SecSp.cen 𝒜 h X.v₀ + (SecSp 𝒜 h).toBase m (mkM 𝒜 h m (p, x))) = (EndBundle.sec (isMatched_mapBundle 𝒜 h) 3 (Nat.le_succ 2)).toBase m x :=
    (zero_add _).trans (congrArg Prod.snd (ScBanach.prod_toBase _ _ m _))
  rw [SecSp.val, h1, sev_base]

theorem val_ptN (m : ℕ) (b : ↥(pvQ X)) (x : CV X 𝒜 h × secF 𝒜 h m) (y : (NodedSurface.sigma X.Y).S) :
    SecSp.val (ptN M χ x₀ m b x) y = (mapBundle 𝒜 h).nodField x.1.2.2.2 y + sev (mapBundle 𝒜 h).isMatched_free (Nat.le_succ 2) 0 y ((sec (mapBundle 𝒜 h).isMatched_free 3 (Nat.le_succ 2)).toBase m (shF M χ x₀ m x.1 x.2)) := by
  rw [ptN, val_cen_add, secV, splitNodes_sev, sev_base, add_comm]

/-- **Near a puncture the fields of the values at the nodes are zero**, for all values at once. -/
theorem nodField_zero_near {q : (NodedSurface.sigma X.Y).S} (hq : q ∈ X.B.punct) : ∀ᶠ y in 𝓝 q, ∀ w : (mapBundle 𝒜 h).nodVal, (mapBundle 𝒜 h).nodField w y = 0 := by
  classical
  have hq' : q ∈ (endSystem δ X.hB).pts := Or.inl hq
  filter_upwards [part_near (W := endSystem δ X.hB) ⟨q, hq'⟩] with y hy w
  rw [nodField_apply, Finset.sum_eq_single (⟨q, hq'⟩ : (endSystem δ X.hB).pts) (fun x' _ hx' => by rw [hy.2.2 (Sum.inr x') fun h => hx' (Sum.inr_injective h), zero_smul]) (by simp), w.2.1 ⟨q, hq'⟩ hq, smul_zero, map_zero]

end SFT.Filler
