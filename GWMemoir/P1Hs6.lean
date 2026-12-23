import GWMemoir.P1Hs5
import GWMemoir.P1Zb9

/-!
# Multiplication of forms by coefficients depending on a section along a smooth map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 5.7 (p. 164), §5.1
(pp. 163–169) and Definition 2.52 (p. 53), over `S²`, for the sections of `u*TS²` at an arbitrary
smooth map `u : S² → S²`.  At `u = id` this is `GWMemoir.P1BunT17`, `GWMemoir.P1BunT29`.

* `P1hsCoef A d K L`: coefficient functions `g_{ikl}(p, λ, c)`, smooth and vanishing at `0`;
* `p1hsC_clm`: `ζ ↦ g(p, λ, ξ) ζ` for a given section `ξ` of `u*TS²`; **`p1hsC_F_isScSmooth`**,
  **`p1hsC_F₁_isScSmooth`**: it is sc-smooth in `(λ, ξ, ζ)` on `[0]` and on `[1]`;
* `p1hsRd`: the reading of a section in the discs; **`p1hs_exists_coef`**: coefficients from
  functions which are smooth near the reading of a section; `p1hs_near`;
* **`p1hsFib_coef`**: the fibre maps `P1BvFib` of the multiplication;
* **`p1hs_coef_rep`**: the product represents `y ↦ L(y) ∘ ζ(y)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The coefficients and the products on the levels -/

variable {u : sphere3.S → S2}

/-- **The coefficient functions** `g_{ikl}(p, λ, c)`: smooth and vanishing at `0`. -/
structure P1hsCoef (A : SectionAtlas (E := E2) sphere3 u) (d K L : ℕ) where
  g : Fin A.nd → Fin K → Fin L →
    (Fin 2 ⊕ Fin d ⊕ Fin (Module.finrank ℝ E2) → ℝ) → ℝ
  cd : ∀ i k l, ContDiff ℝ ∞ (g i k l)
  g0 : ∀ i k l, g i k l 0 = 0

/-- **The inputs of the coefficients**: the parameters `ℝᵈ` and the blocks of a section. -/
abbrev p1hsCX (A : SectionAtlas (E := E2) sphere3 u) (d : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) : ScBanach :=
  (ScBanach.const (Fin d → ℝ)).prod (blocks A δ h0 hmono)

section Lvl

variable {E' E'' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [InnerProductSpace ℝ E''] [FiniteDimensional ℝ E'']
  {A : SectionAtlas (E := E2) sphere3 u} {d : ℕ}
  (g : P1hsCoef A d (Module.finrank ℝ E'') (Module.finrank ℝ E'))
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "SA" => blocks A δ h0 hmono
local notation "FI" => fibreBlocks (p1nsCst E' A) δ h0 hmono
local notation "FO" => fibreBlocks (p1nsCst E'' A) δ h0 hmono
local notation "ΛX" => p1hsCX A d δ h0 hmono

/-- The inputs `(χ λ, rec_i ξ)` on level `n`. -/
def p1hsC_in (n : ℕ) (lam : Fin d → ℝ) (v : (SA) n) (i : Fin A.nd) :
    Fin d ⊕ Fin (Module.finrank ℝ E2) → H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  Sum.elim (fun j => lam j • toHK contDiff_chiP tsupport_chiP (3 + n) (Neck.δ_nonneg δ h0 hmono n))
    (S2DegLin.s2recT hu hA G δ h0 hmono n v i)

/-- The point at which the coefficients are evaluated. -/
def p1hsC_pt (n : ℕ) (lam : Fin d → ℝ) (v : (SA) n) (i : Fin A.nd) (x : ℝ × ℝ) :
    Fin 2 ⊕ Fin d ⊕ Fin (Module.finrank ℝ E2) → ℝ :=
  Sum.elim (fun m => s2aPt m x) (Sum.elim (fun j => lam j * chiP x) fun l =>
    H.val ((recOp sphere3_chartsOnto hu hA G δ h0 hmono n v).1 (i, l)) x)

/-- The coefficient `g_{ikl}(p, χ λ, rec_i ξ)` on level `n`. -/
def p1hsC_cf (n : ℕ) (lam : Fin d → ℝ) (v : (SA) n) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E'')) (l : Fin (Module.finrank ℝ E')) :
    H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  NcAny.compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n) (g.cd i k l) (g.g0 i k l)
    (S2DegLin.s2aT δ h0 hmono n) (p1hsC_in hu hA G δ h0 hmono n lam v i)

lemma contDiff_p1hsC_in (n : ℕ) (i : Fin A.nd) :
    ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (SA) n => p1hsC_in hu hA G δ h0 hmono n q.1 q.2 i := by
  refine contDiff_pi.2 fun o => ?_
  cases o with
  | inl j =>
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).contDiff.comp
      contDiff_fst).smul contDiff_const
  | inr l =>
    exact (contDiff_pi.1 (S2DegLin.contDiff_s2recT hu hA G δ h0 hmono n i) l).comp contDiff_snd

lemma contDiff_p1hsC_cf (n : ℕ) (i k l) :
    ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (SA) n => p1hsC_cf g hu hA G δ h0 hmono n q.1 q.2 i k l :=
  (NcAny.contDiff_compHVP _ _ _ _ _).comp (contDiff_p1hsC_in hu hA G δ h0 hmono n i)

lemma coeFn_p1hsC_cf (n : ℕ) (lam : Fin d → ℝ) (v : (SA) n) (i k l) :
    (H.val (p1hsC_cf g hu hA G δ h0 hmono n lam v i k l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      g.g i k l (p1hsC_pt hu hA G δ h0 hmono n lam v i x) := by
  have hs : ∀ j : Fin d, (H.val (lam j • toHK contDiff_chiP tsupport_chiP (3 + n)
      (Neck.δ_nonneg δ h0 hmono n)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => lam j * chiP x := fun j => by
    filter_upwards [Lp.coeFn_smul (lam j) (H.val (toHK contDiff_chiP tsupport_chiP (3 + n)
        (Neck.δ_nonneg δ h0 hmono n))),
      val_toHK contDiff_chiP tsupport_chiP (3 + n) (Neck.δ_nonneg δ h0 hmono n)] with x h1 h2
    rw [show H.val (lam j • toHK contDiff_chiP tsupport_chiP (3 + n)
        (Neck.δ_nonneg δ h0 hmono n)) = lam j • H.val (toHK contDiff_chiP tsupport_chiP (3 + n)
        (Neck.δ_nonneg δ h0 hmono n)) from
      map_smul (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _, h1, Pi.smul_apply, h2,
      smul_eq_mul]
  filter_upwards [NcAny.val_compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n)
    (g.cd i k l) (g.g0 i k l) (S2DegLin.s2aT δ h0 hmono n) (p1hsC_in hu hA G δ h0 hmono n lam v i),
    S2DegLin.coeFn_s2aT δ h0 hmono n, ae_all_iff.2 hs] with x h1 h2 h3
  rw [p1hsC_cf, h1]
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr o =>
    cases o with
    | inl j => exact h3 j
    | inr l => rfl

lemma p1hsC_pt_toBase (n : ℕ) (lam : Fin d → ℝ) (v : (SA) n) (i : Fin A.nd) (x : ℝ × ℝ) :
    p1hsC_pt hu hA G δ h0 hmono n lam v i x =
      p1hsC_pt hu hA G δ h0 hmono 0 lam ((SA).toBase n v) i x := by
  simp only [p1hsC_pt, S2DegLin.val_recOp_toBase n v]

/-- The disc block `(i, e, k)` on the levels `(n, n')`. -/
def p1hsC_blk (n n' : ℕ) (h : n' ≤ n + 1) (lam : Fin d → ℝ) (v : (SA) n) (w : (FI) n')
    (o : Ix (p1nsCst E'' A)) : H (2 + n') (Neck.δ_nonneg δ h0 hmono n') :=
  ∑ l : Fin (Module.finrank ℝ E'), p1buC_mul δ h0 hmono n n' h
    (p1hsC_cf g hu hA G δ h0 hmono n lam v o.1 o.2.2 l) (w.1 (o.1, o.2.1, l))

/-- **The multiplication on the levels `(n, n')`**; `0` on the neck blocks (there are none). -/
def p1hsC_L (n n' : ℕ) (h : n' ≤ n + 1) (lam : Fin d → ℝ) (v : (SA) n) (w : (FI) n') : (FO) n' :=
  ((fun o => p1hsC_blk g hu hA G δ h0 hmono n n' h lam v w o),
    (0 : (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E'') =>
      Neck.scCylOff 2 δ h0 hmono) n'))

lemma coeFn_p1hsC_blk (n n' : ℕ) (h : n' ≤ n + 1) (lam : Fin d → ℝ) (v : (SA) n) (w : (FI) n')
    (o : Ix (p1nsCst E'' A)) :
    (H.val (p1hsC_blk g hu hA G δ h0 hmono n n' h lam v w o) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      ∑ l : Fin (Module.finrank ℝ E'), g.g o.1 o.2.2 l (p1hsC_pt hu hA G δ h0 hmono n lam v o.1 p) *
        H.val (w.1 (o.1, o.2.1, l)) p := by
  filter_upwards [S2DegLin.s2_coeFn_sumH fun l : Fin (Module.finrank ℝ E') =>
      p1buC_mul δ h0 hmono n n' h
      (p1hsC_cf g hu hA G δ h0 hmono n lam v o.1 o.2.2 l) (w.1 (o.1, o.2.1, l)),
    ae_all_iff.2 fun l : Fin (Module.finrank ℝ E') => val_p1buC_mul δ h0 hmono n n' h
      (p1hsC_cf g hu hA G δ h0 hmono n lam v o.1 o.2.2 l) (w.1 (o.1, o.2.1, l)),
    ae_all_iff.2 fun l : Fin (Module.finrank ℝ E') =>
      coeFn_p1hsC_cf g hu hA G δ h0 hmono n lam v o.1 o.2.2 l] with p h1 h2 h3
  rw [p1hsC_blk, h1]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h2 l, h3 l]

/-- **The maps on the levels agree along the inclusions.** -/
theorem p1hsC_L_toBase (n n' : ℕ) (h : n' ≤ n + 1) (lam : Fin d → ℝ) (v : (SA) n)
    (w : (FI) n') :
    (FO).toBase n' (p1hsC_L g hu hA G δ h0 hmono n n' h lam v w) =
      p1hsC_L g hu hA G δ h0 hmono 0 0 (by omega) lam ((SA).toBase n v) ((FI).toBase n' w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim (α := Fin A.nn) jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine (val_fibre_toBase (A := p1nsCst E'' A) n' _ o).trans (Lp.ext ?_)
  filter_upwards [coeFn_p1hsC_blk g hu hA G δ h0 hmono n n' h lam v w o,
    coeFn_p1hsC_blk g hu hA G δ h0 hmono 0 0 (by omega) lam ((SA).toBase n v)
      ((FI).toBase n' w) o] with p h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [p1hsC_pt_toBase]
  exact congrArg (fun z : Lp ℝ 2 cyl => g.g o.1 o.2.2 l
    (p1hsC_pt hu hA G δ h0 hmono 0 lam ((SA).toBase n v) o.1 p) * (z : ℝ × ℝ → ℝ) p)
    (val_fibre_toBase (A := p1nsCst E' A) n' w (o.1, o.2.1, l)).symm

/-- **The map on the levels `(n, n')` is `C^∞`.** -/
theorem contDiff_p1hsC_L (n n' : ℕ) (h : n' ≤ n + 1) :
    ContDiff ℝ ∞ fun q : ((Fin d → ℝ) × (SA) n) × (FI) n' =>
      p1hsC_L g hu hA G δ h0 hmono n n' h q.1.1 q.1.2 q.2 := by
  refine (contDiff_pi.2 fun o => ContDiff.sum fun l _ => ?_).prodMk contDiff_const
  exact ((p1buC_mul δ h0 hmono n n' h).contDiff.comp
    ((contDiff_p1hsC_cf g hu hA G δ h0 hmono n _ _ _).comp contDiff_fst)).clm_apply
    ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Ix (p1nsCst E' A) => H (2 + n') (Neck.δ_nonneg δ h0 hmono n'))
      (o.1, o.2.1, l)).contDiff.comp (contDiff_fst.comp contDiff_snd))

/-! ## 3. sc-smoothness -/

/-- **The multiplication on level `0`**, a map `(ℝᵈ ⊕ H) ⊕ F → F`. -/
def p1hsC_F : ((ΛX).prod (FI)) 0 → (FO) 0 := fun q =>
  p1hsC_L g hu hA G δ h0 hmono 0 0 (by omega) (q.1.1 : Fin d → ℝ) q.1.2 q.2

/-- **The multiplication with the form on level `1`.** -/
def p1hsC_F₁ : ((ΛX).prod (FI).shift) 0 → (FO).shift 0 := fun q =>
  p1hsC_L g hu hA G δ h0 hmono 0 1 le_rfl (q.1.1 : Fin d → ℝ) q.1.2 q.2

lemma p1hsC_F₁_base (lam : (ΛX) 0) (w : (FI) 1) :
    (FO).toBase 1 (p1hsC_F₁ g hu hA G δ h0 hmono (lam, w)) =
      p1hsC_F g hu hA G δ h0 hmono (lam, (FI).toBase 1 w) :=
  p1hsC_L_toBase g hu hA G δ h0 hmono 0 1 le_rfl _ _ _

lemma p1hsC_toBase_X {F : ScBanach} (m : ℕ) (x : ((ΛX).prod F) m) :
    ((ΛX).prod F).toBase m x = (((x.1.1 : Fin d → ℝ), (SA).toBase m x.1.2), F.toBase m x.2) := by
  rw [ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.const_toBase]

/-- **`p1hsC_F` has `C^∞` level maps.** -/
theorem lvl_p1hsC_F : LacLvl (E := (ΛX).prod (FI)) (F := FO) (p1hsC_F g hu hA G δ h0 hmono) := by
  have hb : ∀ m (x : ((ΛX).prod (FI)) m), (FO).toBase m
      (p1hsC_L g hu hA G δ h0 hmono m m (by omega) (x.1.1 : Fin d → ℝ) x.1.2 x.2) =
        p1hsC_F g hu hA G δ h0 hmono (((ΛX).prod (FI)).toBase m x) := fun m x => by
    rw [p1hsC_toBase_X]
    exact p1hsC_L_toBase g hu hA G δ h0 hmono m m _ _ _ _
  refine ⟨fun m x => ⟨_, hb m x⟩, fun m => ?_⟩
  rw [show levelMap (p1hsC_F g hu hA G δ h0 hmono) m = fun x : ((ΛX).prod (FI)) m =>
    p1hsC_L g hu hA G δ h0 hmono m m (by omega) (x.1.1 : Fin d → ℝ) x.1.2 x.2 from
      funext fun x => levelMap_eq_of_toBase_eq (hb m x)]
  exact contDiff_p1hsC_L g hu hA G δ h0 hmono m m (by omega)

/-- **`p1hsC_F₁` has `C^∞` level maps.** -/
theorem lvl_p1hsC_F₁ :
    LacLvl (E := (ΛX).prod (FI).shift) (F := (FO).shift) (p1hsC_F₁ g hu hA G δ h0 hmono) := by
  have hb : ∀ m (x : ((ΛX).prod (FI).shift) m), (FO).shift.toBase m
      (p1hsC_L g hu hA G δ h0 hmono m (m + 1) le_rfl (x.1.1 : Fin d → ℝ) x.1.2 x.2) =
        p1hsC_F₁ g hu hA G δ h0 hmono (((ΛX).prod (FI).shift).toBase m x) := fun m x => by
    rw [p1hsC_toBase_X]
    refine (FO).toBase_injective 1 ?_
    refine ((FO).shift_toBase m _).symm.trans ?_
    refine (p1hsC_L_toBase g hu hA G δ h0 hmono m (m + 1) le_rfl _ _ _).trans ?_
    refine Eq.trans ?_ (p1hsC_L_toBase g hu hA G δ h0 hmono 0 1 le_rfl _ _ _).symm
    congr 1
    exact (FI).shift_toBase m x.2
  refine ⟨fun m x => ⟨_, hb m x⟩, fun m => ?_⟩
  rw [show levelMap (E := (ΛX).prod (FI).shift) (F := (FO).shift)
      (p1hsC_F₁ g hu hA G δ h0 hmono) m = fun x : ((ΛX).prod (FI).shift) m =>
    p1hsC_L g hu hA G δ h0 hmono m (m + 1) le_rfl (x.1.1 : Fin d → ℝ) x.1.2 x.2 from
      funext fun x => levelMap_eq_of_toBase_eq (hb m x)]
  exact contDiff_p1hsC_L g hu hA G δ h0 hmono m (m + 1) le_rfl

/-- **The multiplication is sc-smooth.** -/
theorem p1hsC_F_isScSmooth : IsScSmooth univ (p1hsC_F g hu hA G δ h0 hmono) :=
  (lvl_p1hsC_F g hu hA G δ h0 hmono).isScSmooth isOpen_univ

/-- **The multiplication on the `[1]`-parts is sc-smooth.** -/
theorem p1hsC_F₁_isScSmooth : IsScSmooth (E := (ΛX).prod (FI).shift) (F := (FO).shift) univ
    (p1hsC_F₁ g hu hA G δ h0 hmono) :=
  (lvl_p1hsC_F₁ g hu hA G δ h0 hmono).isScSmooth isOpen_univ

/-- **The multiplication for given `(λ, ξ)`**, a continuous linear map of the forms. -/
def p1hsC_clm (lam : (ΛX) 0) : (FI) 0 →L[ℝ] (FO) 0 :=
  (ContinuousLinearMap.pi fun o : Ix (p1nsCst E'' A) => ∑ l : Fin (Module.finrank ℝ E'),
      (p1buC_mul δ h0 hmono 0 0 (by omega)
        (p1hsC_cf g hu hA G δ h0 hmono 0 (lam.1 : Fin d → ℝ) lam.2 o.1 o.2.2 l)).comp
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Ix (p1nsCst E' A) => H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0))
          (o.1, o.2.1, l)).comp (ContinuousLinearMap.fst ℝ _ _))).prod 0

lemma p1hsC_clm_apply (lam : (ΛX) 0) (w : (FI) 0) :
    p1hsC_clm g hu hA G δ h0 hmono lam w = p1hsC_F g hu hA G δ h0 hmono (lam, w) := by
  refine Prod.ext (funext fun o => ?_) rfl
  change (∑ l : Fin (Module.finrank ℝ E'), (p1buC_mul δ h0 hmono 0 0 (by omega)
        (p1hsC_cf g hu hA G δ h0 hmono 0 (lam.1 : Fin d → ℝ) lam.2 o.1 o.2.2 l)).comp
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Ix (p1nsCst E' A) => H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0))
          (o.1, o.2.1, l)).comp (ContinuousLinearMap.fst ℝ _ _))) w = _
  erw [_root_.sum_apply]
  rfl

variable {g hu hA G δ h0 hmono}

/-- **The disc blocks of the multiplication** at a representative `v` of `ξ`: on the closed disc
the coefficients are evaluated at `(p, λ, cU_i ξ)`, off it the blocks vanish when those of the
form do. -/
theorem p1hsC_blk_pt {ξ : Section E2 sphere3} {v : (SA) 0} (hr : IsRep ξ v) (lam : Fin d → ℝ)
    {w : (FI) 0} {f : Fin A.nd → Fin 2 → Fin (Module.finrank ℝ E') → ℝ × ℝ → ℝ}
    (hw : ∀ i e l, (H.val (w.1 (i, e, l)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p * f i e l p)
    (i : Fin A.nd) (e : Fin 2) (k : Fin (Module.finrank ℝ E'')) :
    (H.val ((p1hsC_F g hu hA G δ h0 hmono (((lam, v) : (ΛX) 0), w)).1 (i, e, k)) : ℝ × ℝ → ℝ)
      =ᵐ[cyl] fun p => discCut p * ∑ l : Fin (Module.finrank ℝ E'),
        g.g i k l (Sum.elim (fun m => s2aPt m p) (Sum.elim lam fun l => cU A i l ξ p)) *
          f i e l p := by
  filter_upwards [coeFn_p1hsC_blk g hu hA G δ h0 hmono 0 0 (by omega) lam v w (i, e, k),
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto hu hA G δ h0 hmono hr i l,
    ae_all_iff.2 fun l => hw i e l, ae_disc_or_ext] with x h1 h2 h3 h4
  refine h1.trans ?_
  simp only [h3]
  rcases h4 with ⟨-, hxD | hxE⟩
  · have hxc : x ∈ closedDisc := discD_sub_closedDisc hxD
    have hy : p1hsC_pt hu hA G δ h0 hmono 0 lam v i x =
        Sum.elim (fun m => s2aPt m x) (Sum.elim lam fun l => cU A i l ξ x) := by
      simp only [p1hsC_pt, h2, chiP_eq_one hxc, one_mul, mul_one]
      rfl
    rw [hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  · have hcl := not_mem_closedDisc_of_extD hxE
    simp only [discCut_eq_zero hcl, zero_mul, mul_zero, Finset.sum_const_zero]

end Lvl

/-! ## 2. Coefficients from locally smooth functions -/

section Coef

variable {E' E'' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [InnerProductSpace ℝ E''] [FiniteDimensional ℝ E'']
  {A : SectionAtlas (E := E2) sphere3 u} {d : ℕ}

/-- The reading `c̃_i ξ(p)` of a section in the disc `i`. -/
def p1hsRd (A : SectionAtlas (E := E2) sphere3 u) (ξ : Section E2 sphere3) (i : Fin A.nd)
    (p : ℝ × ℝ) : E2 := S2DegLin.s2C u (A.center i) ξ (sphere3.place (A.center i) (A.ε i) p)

lemma continuousOn_p1hsRd (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hA : DiscsInCharts A)
    {ξ : Section E2 sphere3}
    (hc : IsContSection u ξ) (i : Fin A.nd) : ContinuousOn (p1hsRd A ξ i) closedDisc := by
  have h : ∀ p, p1hsRd A ξ i p = ∑ k, cU A i k ξ p • Module.finBasis ℝ E2 k := fun p =>
    ((Module.finBasis ℝ E2).sum_repr _).symm
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  rw [show p1hsRd A ξ i = fun p => ∑ k, cU A i k ξ p • Module.finBasis ℝ E2 k from funext h]
  exact tendsto_finsetSum _ fun k _ => (continuousAt_cU sphere3_chartsOnto hu hA hc i k
    (closedDisc_sub_KP hp)).smul continuousAt_const

/-- **Coefficients from locally smooth functions.** -/
theorem p1hs_exists_coef (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u) (hA : DiscsInCharts A)
    {ξ₀ : Section E2 sphere3}
    (hc : IsContSection u ξ₀) {lam₀ : Fin d → ℝ} (h0 : lam₀ ≠ 0)
    {f : Fin A.nd → P1BvArg d → E' →L[ℝ] E''} {Ω : Fin A.nd → Set (P1BvArg d)}
    (hΩ : ∀ i, IsOpen (Ω i)) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (Ω i))
    (hK : ∀ i, ∀ p ∈ closedDisc, (p, lam₀, p1hsRd A ξ₀ i p) ∈ Ω i) :
    ∃ (g : P1hsCoef A d (Module.finrank ℝ E'') (Module.finrank ℝ E')) (ε : ℝ), 0 < ε ∧
      ∀ i, ∀ p ∈ closedDisc, ∀ (lam : Fin d → ℝ) (c : E2), ‖lam - lam₀‖ < ε →
        ‖c - p1hsRd A ξ₀ i p‖ < ε → (p, lam, c) ∈ Ω i ∧
          ∀ k l, g.g i k l (p1bvCoord p lam c) =
            crd k (f i (p, lam, c) (Module.finBasis ℝ E' l)) := by
  -- the compact sets and the cut-offs
  let K : Fin A.nd → Set (P1BvArg d) := fun i =>
    (fun p => (p, lam₀, p1hsRd A ξ₀ i p)) '' closedDisc
  have hKc : ∀ i, IsCompact (K i) := fun i => isCompact_closedDisc.image_of_continuousOn
    (continuousOn_id.prodMk (continuousOn_const.prodMk (continuousOn_p1hsRd hu hA hc i)))
  let Ω' : Fin A.nd → Set (P1BvArg d) := fun i => Ω i ∩ {(0 : P1BvArg d)}ᶜ
  have hΩ' : ∀ i, IsOpen (Ω' i) := fun i => (hΩ i).inter isOpen_compl_singleton
  have hKΩ : ∀ i, K i ⊆ Ω' i := by
    rintro i _ ⟨p, hp, rfl⟩
    exact ⟨hK i p hp, fun h => h0 (congrArg (fun q : P1BvArg d => q.2.1) h)⟩
  have hex : ∀ i, ∃ χ : P1BvArg d → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, x ∉ Ω' i → χ =ᶠ[𝓝 x] 0) ∧
      ∃ O : Set (P1BvArg d), IsOpen O ∧ K i ⊆ O ∧ O ⊆ Ω' i ∧ ∀ x ∈ O, χ x = 1 := by
    intro i
    obtain ⟨χ, h0', h1', -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, P1BvArg d)
      (n := ⊤) (hΩ' i).isClosed_compl (hKc i).isClosed (disjoint_compl_left_iff_subset.2 (hKΩ i))
    obtain ⟨O, hO, hKO, hO1⟩ := eventually_nhdsSet_iff_exists.1 h1'
    refine ⟨χ, contMDiff_iff_contDiff.1 χ.contMDiff, fun x hx => ?_, O ∩ Ω' i,
      hO.inter (hΩ' i), subset_inter hKO (hKΩ i), inter_subset_right, fun x hx => hO1 x hx.1⟩
    exact Filter.Eventually.filter_mono (nhds_le_nhdsSet hx) h0'
  choose χ hχ hχ0 O hOo hKO hOΩ hχ1 using hex
  have hsm : ∀ i k l, ContDiff ℝ ∞ fun x => χ i x * crd k (f i x (Module.finBasis ℝ E' l)) := by
    intro i k l
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Ω' i
    · have h1 : ContDiffAt ℝ ∞ (f i) x := (hf i).contDiffAt ((hΩ i).mem_nhds hx.1)
      exact (hχ i).contDiffAt.mul
        ((contDiff_crd k).contDiffAt.comp x (h1.clm_apply contDiffAt_const))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hχ0 i x hx] with y hy
      rw [hy]
      exact zero_mul _
  have hthick : ∀ i, ∃ ε > 0, Metric.thickening ε (K i) ⊆ O i := fun i =>
    (hKc i).exists_thickening_subset_open (hOo i) (hKO i)
  choose e he hesub using hthick
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε ∈ Ioi (0 : ℝ) ∧ ∀ i, ε < e i := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) ∧ ∀ i, ε < e i :=
      (eventually_mem_nhdsWithin).and (eventually_all.2 fun i =>
        (eventually_lt_nhds (he i)).filter_mono nhdsWithin_le_nhds)
    exact h.exists
  refine ⟨⟨fun i k l q => χ i (p1bvConv d q) * crd k (f i (p1bvConv d q) (Module.finBasis ℝ E' l)),
    fun i k l => (hsm i k l).comp contDiff_p1bvConv, fun i k l => ?_⟩, ε, hε.1,
    fun i p hp lam c hlam hcc => ?_⟩
  · have h : χ i (0 : P1BvArg d) = 0 := (hχ0 i 0 fun h => h.2 rfl).self_of_nhds
    rw [p1bvConv_zero, h, zero_mul]
  · have hm : (p, lam, c) ∈ O i := by
      refine hesub i (Metric.mem_thickening_iff.2 ⟨_, ⟨p, hp, rfl⟩, ?_⟩)
      refine lt_of_le_of_lt ?_ (hε.2 i)
      rw [dist_eq_norm]
      refine max_le ?_ (max_le hlam.le hcc.le)
      change ‖p - p‖ ≤ ε
      rw [sub_self, norm_zero]
      exact le_of_lt hε.1
    refine ⟨(hOΩ i hm).1, fun k l => ?_⟩
    change χ i (p1bvConv d (p1bvCoord p lam c)) *
      crd k (f i (p1bvConv d (p1bvCoord p lam c)) (Module.finBasis ℝ E' l)) = _
    rw [p1bvConv_coord hp, hχ1 i _ hm, one_mul]

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The readings depend continuously on the representative.** -/
theorem p1hs_near {hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u} {hA : DiscsInCharts A}
    {ξ ξ₀ : Section E2 sphere3} (hc : IsContSection u ξ)
    (hc₀ : IsContSection u ξ₀) {v v₀ : (blocks A δ h0 hmono) 0} (hr : IsRep ξ v)
    (hr₀ : IsRep ξ₀ v₀) {ε : ℝ} (hv : ‖v - v₀‖ * (S2DegLin.s2SupK hu A hA + 1) < ε)
    (i : Fin A.nd) {p : ℝ × ℝ}
    (hp : p ∈ closedDisc) : ‖p1hsRd A ξ i p - p1hsRd A ξ₀ i p‖ < ε := by
  have hK := S2DegLin.s2SupK_nonneg hu A hA
  have h1 := S2DegLin.s2_sup_bound hu hA (IsContSection.add hc (IsContSection.smul hc₀ (-1)))
    (IsRep.add hr (IsRep.smul hr₀ (-1))) i (closedDisc_sub_KP hp)
  have e : S2DegLin.s2C u (A.center i) (ξ + (-1 : ℝ) • ξ₀) (sphere3.place (A.center i) (A.ε i) p) =
      p1hsRd A ξ i p - p1hsRd A ξ₀ i p := by
    refine (map_add (tangentCoordChange 𝓘(ℝ, E2) _ _ _) _ _).trans ?_
    refine (congrArg (_ + ·) (map_smul (tangentCoordChange 𝓘(ℝ, E2) _ _ _) (-1 : ℝ) _)).trans ?_
    rw [neg_one_smul, ← sub_eq_add_neg]
    rfl
  rw [e, neg_one_smul, ← sub_eq_add_neg] at h1
  refine h1.trans_lt (lt_of_le_of_lt ?_ hv)
  nlinarith [norm_nonneg (v - v₀)]

variable {g : P1hsCoef A d (Module.finrank ℝ E'') (Module.finrank ℝ E')}
  {hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u} {hA : DiscsInCharts A} {G : GlueData A}

local notation "ΛX" => p1hsCX A d δ h0 hmono
local notation "FI" => fibreBlocks (p1nsCst E' A) δ h0 hmono

/-- **The rows of the product.** -/
theorem p1hs_coef_rows {ξ : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep ξ v)
    (lam : Fin d → ℝ) {T : Fin A.nd → ℝ × ℝ → E' →L[ℝ] E''}
    (hT : ∀ i, ∀ p ∈ closedDisc, ∀ k l, g.g i k l (p1bvCoord p lam (p1hsRd A ξ i p)) =
      crd k (T i p (Module.finBasis ℝ E' l)))
    {w : (FI) 0} {z : Fin A.nd → Fin 2 → ℝ × ℝ → E'}
    (hw : ∀ i e l, (H.val (w.1 (i, e, l)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p * crd l (z i e p))
    (i : Fin A.nd) (e : Fin 2) (k : Fin (Module.finrank ℝ E'')) :
    (H.val ((p1hsC_clm g hu hA G δ h0 hmono (((lam, v) : (ΛX) 0)) w).1 (i, e, k)) : ℝ × ℝ → ℝ)
      =ᵐ[cyl] fun p => discCut p * crd k (T i p (z i e p)) := by
  have h := p1hsC_blk_pt (g := g) (hu := hu) (hA := hA) (G := G) hr lam hw i e k
  rw [p1hsC_clm_apply]
  refine h.trans (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ closedDisc
  · change discCut p * _ = discCut p * _
    congr 1
    rw [← p1bta_sum_crd (T i p) k (z i e p)]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    exact hT i p hp k l
  · change discCut p * _ = discCut p * _
    rw [discCut_eq_zero hp, zero_mul, zero_mul]

/-- **The product represents `y ↦ L(y) ∘ ζ(y)`**, `L(y) : E' → E''`. -/
theorem p1hs_coef_rep {g : P1hsCoef A d (Module.finrank ℝ E'') (Module.finrank ℝ E')}
    {ξ : Section E2 sphere3} {v : (blocks A δ h0 hmono) 0} (hr : IsRep ξ v)
    (lam : Fin d → ℝ) {L : S2 → E' →L[ℝ] E''}
    (hT : ∀ i, ∀ p ∈ closedDisc, ∀ k l, g.g i k l (p1bvCoord p lam (p1hsRd A ξ i p)) =
      crd k (L (p1bt9y (A.center i) (A.ε i) p) (Module.finBasis ℝ E' l)))
    {ζ : Form E' sphere3} {w : (fibreBlocks (p1nsCst E' A) δ h0 hmono) 0}
    (hw : IsFormRep (A := p1nsCst E' A) ζ w) :
    IsFormRep (A := p1nsCst E'' A) (δ := δ) (h0 := h0) (hmono := hmono) (p1bvMl L ζ)
      (p1hsC_clm g hu hA G δ h0 hmono (((lam, v) : (p1hsCX A d δ h0 hmono) 0)) w) := by
  refine ⟨fun i e k => ?_, fun j => (isEmpty_neck_of_nodes_empty rfl A).elim j⟩
  refine (p1hs_coef_rows (hu := hu) (hA := hA) (G := G) hr lam
    (T := fun i p => L (p1bt9y (A.center i) (A.ε i) p))
    (z := fun i e p => formAt (fun _ => (0 : E')) (A.center i) ζ
      (sphere3.discPt (A.center i) (A.ε i) p) (EuclideanSpace.single e 1)) hT
    (fun i e l => hw.1 i e l) i e k).trans (Eventually.of_forall fun p => ?_)
  change discCut p * crd k _ = discCut p * crd k _
  rw [p1bt8_formAt_const (u := fun _ : sphere3.S => (0 : E')) (fun _ => rfl)]
  refine congrArg (fun x => discCut p * crd k x) ?_
  exact (p1bt8_formAt_const (X := sphere3) (u := fun _ : sphere3.S => (0 : E''))
    (fun _ => rfl) (A.center i) (p1bvMl L ζ) _ _).symm

/-! ## 3. The fibre maps -/

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {G₀ : Set ((parDom V W) 0)}

/-- **Multiplication by coefficients** at an sc-smooth argument `m(u) = (λ(u), ξ(u))`. -/
theorem p1hsFib_coef (hG : IsOpen G₀) {m : (parDom V W) 0 → (p1hsCX A d δ h0 hmono) 0}
    (hm : IsScSmooth (E := parDom V W) (F := p1hsCX A d δ h0 hmono) G₀ m) :
    P1BvFib (X := fibreBlocks (p1nsCst E' A) δ h0 hmono)
      (Y := fibreBlocks (p1nsCst E'' A) δ h0 hmono) G₀
      fun u => p1hsC_clm g hu hA G δ h0 hmono (m u) := by
  have hGd : IsScDomain (parDom V W) G₀ := (relOpen_of_isOpen hG).isScDomain
  have key : ∀ {X' : ScBanach}, IsScSmooth (E := (parDom V W).prod X')
      (F := (p1hsCX A d δ h0 hmono).prod X') (G₀ ×ˢ univ) fun p => (m p.1, p.2) := fun {X'} =>
    (IsScSmooth.comp (P1BvFib.dom hG) hGd hm
      (((parDom V W).prodFstOp X').isScSmooth (P1BvFib.dom hG)) fun p hp => hp.1).scPair
        (P1BvFib.dom hG) (((parDom V W).prodSndOp X').isScSmooth (P1BvFib.dom hG))
  refine ⟨?_, fun p => p1hsC_F₁ g hu hA G δ h0 hmono (m p.1, p.2), ?_, fun u _ ζ => ?_⟩
  · refine (IsScSmooth.comp (P1BvFib.dom hG) (isScDomain_univ _)
      (p1hsC_F_isScSmooth g hu hA G δ h0 hmono) key (mapsTo_univ _ _)).congr
        (P1BvFib.dom hG) fun p _ => ?_
    exact (p1hsC_clm_apply g hu hA G δ h0 hmono (m p.1) p.2).symm
  · exact IsScSmooth.comp (P1BvFib.dom hG) (isScDomain_univ _)
      (p1hsC_F₁_isScSmooth g hu hA G δ h0 hmono) key (mapsTo_univ _ _)
  · refine (p1hsC_F₁_base g hu hA G δ h0 hmono (m u) ζ).trans ?_
    exact (p1hsC_clm_apply g hu hA G δ h0 hmono (m u) _).symm

end Coef

end GWMemoir
