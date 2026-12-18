import GWMemoir.P1NSmTo4
import GWMemoir.LocAddBlkMap

/-!
# A composition operator on the sections of `sphere3` with parameters and three inputs

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Prop 4.12 and Thm 5.7
(pp. 107, 164–169: the composition with smooth functions on `H^{3+m,δ_m}`), on `sphere3` with an
atlas `A` of the centre `u = id` (`ncMU`) whose discs lie in the charts, for the chart map
`N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

The inputs are a parameter `λ ∈ ℝᵈ` and three sections of the trivial bundle `S² × ℝ³`, given by
their blocks in the constant atlas `B = p1nsCst E3 A` with the discs of `A`.  For coefficient
functions `g_{i,k}` of `(p, λ, w)` vanishing at `0` (`P1nsCoef`), the disc block `(i, k)` of the
output is

  `β(p) · g_{i,k}(χ p, χ λ, rec_i v₁, rec_i v₂, rec_i v₃)`,

with `χ = chiP`, `β = discCut` and `rec_i` the reconstruction of `GWMemoir.S2SecRec` in the disc
`i` of `B`; on a disc point `y_p` the reconstruction is `χ(p) wᵣ(y_p)` (`recOp_rep`).

* `p1nsChi n`: `χ` on level `n`; `p1nsRec`: the reconstructed coordinates;
* `p1nsComp`, `contDiff_p1nsComp`, `coeFn_p1nsComp`: the composition on level `n`;
* `p1nsX d A`: the sc-Banach space `ℝᵈ ⊕ (blocks B)³` of the inputs;
* `p1nsSB g n`: the output blocks on level `n`, `C^∞` (`contDiff_p1nsSB`), compatible with the
  inclusions (`toBase_p1nsSB`), pointwise (`coeFn_p1nsSB`);
* **`p1nsF g`**: followed by the projection onto the section space, a map
  `p1nsX d A → s2SecSc` with `C^∞` level maps (**`lvl_p1nsF`**), hence sc-smooth
  (**`p1nsF_isScSmooth`**); on inputs whose output blocks lie in the section space it is these
  blocks (`p1nsF_coe_of_mem`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-- The index set of the inputs other than the point: `d` parameters and three sections of
`ℝ³`, coordinate by coordinate. -/
abbrev P1nsIx (d : ℕ) := Fin d ⊕ Fin 3 × Fin (Module.finrank ℝ E3)

/-- **The coefficient functions**: smooth and vanishing at `0`. -/
structure P1nsCoef (A : SectionAtlas (E := E2) sphere3 ncMU) (d : ℕ) where
  g : Fin A.nd → Fin (Module.finrank ℝ E2) → (Fin 2 ⊕ P1nsIx d → ℝ) → ℝ
  cd : ∀ i k, ContDiff ℝ ∞ (g i k)
  g0 : ∀ i k, g i k 0 = 0

/-- **The inputs**: `ℝᵈ ⊕ (blocks B)³`, `B = p1nsCst E3 A`. -/
abbrev p1nsX (d : ℕ) (A : SectionAtlas (E := E2) sphere3 ncMU) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) : ScBanach :=
  (ScBanach.const (Fin d → ℝ)).prod ((blocks (p1nsCst E3 A) δ h0 hmono).prod
    ((blocks (p1nsCst E3 A) δ h0 hmono).prod (blocks (p1nsCst E3 A) δ h0 hmono)))

/-- The three sections of an input on level `n`. -/
def p1nsV {d : ℕ} {A : SectionAtlas (E := E2) sphere3 ncMU} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0}
    {hmono : StrictMono δ} {n : ℕ} (x : (p1nsX d A δ h0 hmono) n) :
    Fin 3 → (blocks (p1nsCst E3 A) δ h0 hmono) n :=
  ![x.2.1, x.2.2.1, x.2.2.2]

section Nem

variable {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (GB : GlueData (p1nsCst E3 A)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {d : ℕ}

local notation "BB" => blocks (p1nsCst E3 A) δ h0 hmono

/-- `χ` on level `n`. -/
def p1nsChi (n : ℕ) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  toHK contDiff_chiP tsupport_chiP (3 + n) (Neck.δ_nonneg δ h0 hmono n)

lemma coeFn_p1nsChi (n : ℕ) :
    (H.val (p1nsChi δ h0 hmono n) : ℝ × ℝ → ℝ) =ᵐ[cyl] chiP :=
  val_toHK contDiff_chiP tsupport_chiP _ _

/-- The reconstruction of `GWMemoir.S2SecRec` for the constant atlas `B`. -/
def p1nsRecOp (n : ℕ) : (BB) n →L[ℝ] (BB) n :=
  recOp sphere3_chartsOnto (contMDiff_const (c := (0 : E3))) (p1nsCst_discsInCharts A) GB
    δ h0 hmono n

/-- The coordinates rebuilt in the disc `i`, on level `n`. -/
def p1nsRec (n : ℕ) (v : (BB) n) (i : Fin A.nd) :
    Fin (Module.finrank ℝ E3) → H (3 + n) (Neck.δ_nonneg δ h0 hmono n) := fun l =>
  secProjL (A := p1nsCst E3 A) δ h0 hmono n (i, l) (p1nsRecOp GB δ h0 hmono n v)

lemma val_p1nsRec_toBase (n : ℕ) (v : (BB) n) (i : Fin A.nd) (l : Fin (Module.finrank ℝ E3)) :
    H.val (p1nsRec GB δ h0 hmono n v i l) =
      H.val (p1nsRec GB δ h0 hmono 0 ((BB).toBase n v) i l) := by
  change H.val ((p1nsRecOp GB δ h0 hmono n v).1 (i, l)) =
    H.val ((p1nsRecOp GB δ h0 hmono 0 ((BB).toBase n v)).1 (i, l))
  rw [p1nsRecOp, p1nsRecOp, ← toBase_recOp sphere3_chartsOnto (contMDiff_const (c := (0 : E3)))
    (p1nsCst_discsInCharts A) GB δ h0 hmono (isEmpty_neck_of_nodes_empty rfl _),
    val_blocks_toBase]

/-- The inputs other than the point, on level `n`. -/
def p1nsIn (n : ℕ) (lam : Fin d → ℝ) (v : Fin 3 → (BB) n) (i : Fin A.nd) :
    P1nsIx d → H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  Sum.elim (fun j => lam j • p1nsChi δ h0 hmono n) fun rl => p1nsRec GB δ h0 hmono n (v rl.1) i rl.2

lemma contDiff_p1nsIn (n : ℕ) (i : Fin A.nd) :
    ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (Fin 3 → (BB) n) => p1nsIn GB δ h0 hmono n q.1 q.2 i := by
  refine contDiff_pi.2 fun o => ?_
  cases o with
  | inl j =>
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).contDiff.comp
      contDiff_fst).smul contDiff_const
  | inr rl =>
    exact ((secProjL (A := p1nsCst E3 A) δ h0 hmono n (i, rl.2)).comp
      ((p1nsRecOp GB δ h0 hmono n).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => (BB) n) rl.1).comp
          (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin 3 → (BB) n))))).contDiff

/-- The point `(χ p, χ λ, rec v)` at which the coefficients are evaluated. -/
def p1nsPt (n : ℕ) (lam : Fin d → ℝ) (v : Fin 3 → (BB) n) (i : Fin A.nd) (x : ℝ × ℝ) :
    Fin 2 ⊕ P1nsIx d → ℝ :=
  Sum.elim (fun m => s2aPt m x) (Sum.elim (fun j => lam j * chiP x) fun rl =>
    H.val ((p1nsRecOp GB δ h0 hmono n (v rl.1)).1 (i, rl.2)) x)

variable (g : P1nsCoef A d)

/-- **The composition on level `n`.** -/
def p1nsComp (n : ℕ) (lam : Fin d → ℝ) (v : Fin 3 → (BB) n) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  NcAny.compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n) (g.cd i k) (g.g0 i k)
    (s2aT δ h0 hmono n) (p1nsIn GB δ h0 hmono n lam v i)

lemma contDiff_p1nsComp (n : ℕ) (i : Fin A.nd) (k : Fin (Module.finrank ℝ E2)) :
    ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (Fin 3 → (BB) n) =>
      p1nsComp GB δ h0 hmono g n q.1 q.2 i k :=
  (NcAny.contDiff_compHVP _ _ _ _ _).comp (contDiff_p1nsIn GB δ h0 hmono n i)

lemma coeFn_p1nsComp (n : ℕ) (lam : Fin d → ℝ) (v : Fin 3 → (BB) n) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) :
    (H.val (p1nsComp GB δ h0 hmono g n lam v i k) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      g.g i k (p1nsPt GB δ h0 hmono n lam v i x) := by
  have hs : ∀ j : Fin d, (H.val (lam j • p1nsChi δ h0 hmono n) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => lam j * chiP x := fun j => by
    filter_upwards [Lp.coeFn_smul (lam j) (H.val (p1nsChi δ h0 hmono n)),
      coeFn_p1nsChi δ h0 hmono n] with x h1 h2
    rw [show H.val (lam j • p1nsChi δ h0 hmono n) = lam j • H.val (p1nsChi δ h0 hmono n) from
      map_smul (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _, h1, Pi.smul_apply, h2,
      smul_eq_mul]
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (g.cd i k) (g.g0 i k) (s2aT δ h0 hmono n) (p1nsIn GB δ h0 hmono n lam v i),
    coeFn_s2aT δ h0 hmono n, ae_all_iff.2 hs] with x h1 h2 h3
  rw [p1nsComp, h1]
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr o =>
    cases o with
    | inl j => exact h3 j
    | inr rl => rfl

lemma val_p1nsComp_toBase (n : ℕ) (lam : Fin d → ℝ) (v : Fin 3 → (BB) n) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E2)) :
    H.val (p1nsComp GB δ h0 hmono g n lam v i k) =
      H.val (p1nsComp GB δ h0 hmono g 0 lam (fun r => (BB).toBase n (v r)) i k) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_p1nsComp GB δ h0 hmono g n lam v i k,
    coeFn_p1nsComp GB δ h0 hmono g 0 lam (fun r => (BB).toBase n (v r)) i k] with x h1 h2
  rw [h1, h2]
  congr 1
  funext m
  cases m with
  | inl m => rfl
  | inr o =>
    cases o with
    | inl j => rfl
    | inr rl =>
      exact congrFun (congrArg (fun f : Lp ℝ 2 cyl => (f : ℝ × ℝ → ℝ))
        (val_p1nsRec_toBase GB δ h0 hmono n (v rl.1) i rl.2)) x

/-! ## The sc-Banach space of the inputs -/


lemma p1nsX_toBase (n : ℕ) (x : (p1nsX d A δ h0 hmono) n) :
    (p1nsX d A δ h0 hmono).toBase n x =
      ((x.1 : Fin d → ℝ),
        ((BB).toBase n x.2.1, ((BB).toBase n x.2.2.1, (BB).toBase n x.2.2.2))) := by
  rw [ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.const_toBase]

lemma p1nsV_toBase (n : ℕ) (x : (p1nsX d A δ h0 hmono) n) :
    p1nsV ((p1nsX d A δ h0 hmono).toBase n x) = fun r => (BB).toBase n (p1nsV x r) := by
  rw [p1nsX_toBase]
  funext r
  fin_cases r <;> rfl

/-- **The output blocks on level `n`.** -/
def p1nsSB (n : ℕ) (x : (p1nsX d A δ h0 hmono) n) : (blocks A δ h0 hmono) n :=
  ((fun ik : SIx A => lbBeta δ h0 hmono n
    (p1nsComp GB δ h0 hmono g n (x.1 : Fin d → ℝ) (p1nsV x) ik.1 ik.2)), 0)

lemma contDiff_p1nsV (n : ℕ) :
    ContDiff ℝ ∞ fun x : (p1nsX d A δ h0 hmono) n => ((x.1 : Fin d → ℝ), p1nsV x) := by
  refine contDiff_fst.prodMk (contDiff_pi.2 fun r => ?_)
  fin_cases r
  · exact contDiff_fst.comp contDiff_snd
  · exact contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  · exact contDiff_snd.comp (contDiff_snd.comp contDiff_snd)

lemma contDiff_p1nsSB (n : ℕ) : ContDiff ℝ ∞ (p1nsSB GB δ h0 hmono g n) := by
  have h : ∀ ik : SIx A, ContDiff ℝ ∞ fun x : (p1nsX d A δ h0 hmono) n =>
      lbBeta δ h0 hmono n (p1nsComp GB δ h0 hmono g n (x.1 : Fin d → ℝ) (p1nsV x) ik.1 ik.2) :=
    fun ik => (lbBeta δ h0 hmono n).contDiff.comp
      (ContDiff.comp (g := fun q : (Fin d → ℝ) × (Fin 3 → (BB) n) =>
        p1nsComp GB δ h0 hmono g n q.1 q.2 ik.1 ik.2)
        (f := fun x : (p1nsX d A δ h0 hmono) n => ((x.1 : Fin d → ℝ), p1nsV x))
        (contDiff_p1nsComp GB δ h0 hmono g n ik.1 ik.2) (contDiff_p1nsV δ h0 hmono n))
  exact (contDiff_pi.2 h).prodMk (contDiff_const (c := (0 : (finPiSc fun _ : Fin A.nn ×
    Fin (Module.finrank ℝ E2) => Neck.scCylC δ h0 hmono) n)))

lemma coeFn_p1nsSB (n : ℕ) (x : (p1nsX d A δ h0 hmono) n) (ik : SIx A) :
    (H.val ((p1nsSB GB δ h0 hmono g n x).1 ik) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      discCut p * g.g ik.1 ik.2 (p1nsPt GB δ h0 hmono n (x.1 : Fin d → ℝ) (p1nsV x) ik.1 p) := by
  filter_upwards [coeFn_lbBeta δ h0 hmono n
      (p1nsComp GB δ h0 hmono g n (x.1 : Fin d → ℝ) (p1nsV x) ik.1 ik.2),
    coeFn_p1nsComp GB δ h0 hmono g n (x.1 : Fin d → ℝ) (p1nsV x) ik.1 ik.2] with p h1 h2
  change (H.val (lbBeta δ h0 hmono n
    (p1nsComp GB δ h0 hmono g n (x.1 : Fin d → ℝ) (p1nsV x) ik.1 ik.2)) : ℝ × ℝ → ℝ) p = _
  rw [h1, h2]

lemma toBase_p1nsSB (n : ℕ) (x : (p1nsX d A δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (p1nsSB GB δ h0 hmono g n x) =
      p1nsSB GB δ h0 hmono g 0 ((p1nsX d A δ h0 hmono).toBase n x) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun ik => ?_) (funext fun jk => isEmptyElim jk.1)
  apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine (val_blocks_toBase n _ ik).trans (Lp.ext ?_)
  have e1 := val_p1nsComp_toBase GB δ h0 hmono g n (x.1 : Fin d → ℝ) (p1nsV x) ik.1 ik.2
  filter_upwards [coeFn_lbBeta δ h0 hmono n
      (p1nsComp GB δ h0 hmono g n (x.1 : Fin d → ℝ) (p1nsV x) ik.1 ik.2),
    coeFn_lbBeta δ h0 hmono 0 (p1nsComp GB δ h0 hmono g 0 (x.1 : Fin d → ℝ)
      (fun r => (BB).toBase n (p1nsV x r)) ik.1 ik.2)] with p h1 h2
  change (H.val (lbBeta δ h0 hmono n
    (p1nsComp GB δ h0 hmono g n (x.1 : Fin d → ℝ) (p1nsV x) ik.1 ik.2)) : ℝ × ℝ → ℝ) p =
    (H.val ((p1nsSB GB δ h0 hmono g 0 ((p1nsX d A δ h0 hmono).toBase n x)).1 ik) : ℝ × ℝ → ℝ) p
  have e2 : (p1nsSB GB δ h0 hmono g 0 ((p1nsX d A δ h0 hmono).toBase n x)).1 ik =
      lbBeta δ h0 hmono 0 (p1nsComp GB δ h0 hmono g 0 (x.1 : Fin d → ℝ)
        (fun r => (BB).toBase n (p1nsV x r)) ik.1 ik.2) := by
    change lbBeta δ h0 hmono 0 (p1nsComp GB δ h0 hmono g 0
      ((((p1nsX d A δ h0 hmono).toBase n x).1 : Fin d → ℝ))
      (p1nsV ((p1nsX d A δ h0 hmono).toBase n x)) ik.1 ik.2) = _
    rw [p1nsV_toBase, p1nsX_toBase]
  rw [e2, h1, h2, e1]

/-! ## The map into the section space -/

/-- Level `n` of the map, on the blocks. -/
def p1nsSL (n : ℕ) (x : (p1nsX d A δ h0 hmono) n) : (blocks A δ h0 hmono) n :=
  lbPr hA δ h0 hmono n (p1nsSB GB δ h0 hmono g n x)

lemma toBase_p1nsSL (n : ℕ) (x : (p1nsX d A δ h0 hmono) n) :
    (blocks A δ h0 hmono).toBase n (p1nsSL hA GB δ h0 hmono g n x) =
      p1nsSL hA GB δ h0 hmono g 0 ((p1nsX d A δ h0 hmono).toBase n x) := by
  rw [p1nsSL, toBase_lbPr, toBase_p1nsSB]; rfl

lemma p1nsSL_mem_level (n : ℕ) (x : (p1nsX d A δ h0 hmono) n) :
    p1nsSL hA GB δ h0 hmono g n x ∈
      (blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n := by
  rw [ScBanach.mem_levelSub, toBase_p1nsSL]
  exact lbPr_mem hA δ h0 hmono _

/-- Level `n` of the map into the section space. -/
def p1nsSN (n : ℕ) (x : (p1nsX d A δ h0 hmono) n) : (s2SecSc hA δ h0 hmono) n :=
  ⟨p1nsSL hA GB δ h0 hmono g n x, p1nsSL_mem_level hA GB δ h0 hmono g n x⟩

/-- **The composition operator into the section space.** -/
def p1nsF : (p1nsX d A δ h0 hmono) 0 → (s2SecSc hA δ h0 hmono) 0 :=
  p1nsSN hA GB δ h0 hmono g 0

lemma toBase_p1nsSN (n : ℕ) (x : (p1nsX d A δ h0 hmono) n) :
    (s2SecSc hA δ h0 hmono).toBase n (p1nsSN hA GB δ h0 hmono g n x) =
      p1nsF hA GB δ h0 hmono g ((p1nsX d A δ h0 hmono).toBase n x) := by
  apply Subtype.ext
  rw [s2Sec_coe_toBase]
  exact toBase_p1nsSL hA GB δ h0 hmono g n x

theorem contDiff_p1nsSN (n : ℕ) : ContDiff ℝ ∞ (p1nsSN hA GB δ h0 hmono g n) := by
  have : CompleteSpace ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n) :=
    ((blocks A δ h0 hmono).isClosed_levelSub (isClosed_sectionSpace A δ h0 hmono)
      n).completeSpace_coe
  refine ncFull_contDiff_infty_of_isometry
    ((blocks A δ h0 hmono).levelSub (sectionSpace A δ h0 hmono) n).subtypeₗᵢ ?_
  exact (lbPr hA δ h0 hmono n).contDiff.comp (contDiff_p1nsSB GB δ h0 hmono g n)

/-- **`p1nsF g` has `C^∞` level maps.** -/
theorem lvl_p1nsF : LacLvl (E := p1nsX d A δ h0 hmono) (F := s2SecSc hA δ h0 hmono)
    (p1nsF hA GB δ h0 hmono g) where
  mem m x := ⟨p1nsSN hA GB δ h0 hmono g m x, toBase_p1nsSN hA GB δ h0 hmono g m x⟩
  cd m := by
    have e : levelMap (p1nsF hA GB δ h0 hmono g) m = p1nsSN hA GB δ h0 hmono g m :=
      funext fun x => levelMap_eq_of_toBase_eq (toBase_p1nsSN hA GB δ h0 hmono g m x)
    rw [e]
    exact contDiff_p1nsSN hA GB δ h0 hmono g m

/-- **The composition operator is sc-smooth** on every open set. -/
theorem p1nsF_isScSmooth {U : Set ((p1nsX d A δ h0 hmono) 0)} (hU : IsOpen U) :
    IsScSmooth U (p1nsF hA GB δ h0 hmono g) :=
  (lvl_p1nsF hA GB δ h0 hmono g).isScSmooth hU

/-- On inputs whose output blocks lie in the section space, the map gives these blocks. -/
lemma p1nsF_coe_of_mem {x : (p1nsX d A δ h0 hmono) 0}
    (hx : p1nsSB GB δ h0 hmono g 0 x ∈ sectionSpace A δ h0 hmono) :
    (p1nsF hA GB δ h0 hmono g x).1 = p1nsSB GB δ h0 hmono g 0 x :=
  lbPr_fix hA δ h0 hmono hx

end Nem

end GWMemoir
