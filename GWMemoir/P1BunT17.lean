import GWMemoir.P1BunT10

/-!
# Multiplication of forms by coefficients depending on parameters and on a section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 5.7 (p. 164: the
products `H^{3+m,δ} × H^{2+j,δ'} → H^{2+j,δ'}`, `j ≤ m + 1`), §5.1 (pp. 163–169) and
Definition 2.52 (p. 53), over `S²` with the map `u = id`.

For coefficient functions `g_{ikl}(p, λ, c)` (`P1Bu1Coef`), smooth and vanishing at `0`, `λ` a
point of `ℝᵈ` and `c` the reading of a section `ξ` of `u*TS²` in the disc `i`, the map

  `(λ, ξ, ζ) ↦ ((i, e, k) ↦ ∑_l g_{ikl}(p, χ λ, rec_i ξ) ζ_{(i, e, l)})`

is linear in the form `ζ` and sc-smooth, on the levels `(m, m)` and on the levels `(m, m + 1)`
(the base on level `m`, the fibre on level `m + 1`: the sc-structure of the strong bundles).

* `p1buC_L g n n' h`: the map on the levels `(n, n')`, `n' ≤ n + 1`; `coeFn_p1buC_L`: its values;
  `p1buC_L_toBase`: the maps agree along the inclusions;
* **`p1buC_F_isScSmooth`**, **`p1buC_F₁_isScSmooth`**: `p1buC_F` is sc-smooth, and so is its
  restriction `p1buC_F₁` to `ζ` on level `1`, with values on level `1`; `p1buC_F₁_base`;
* **`p1buC_blk_pt`**: the disc blocks at `v` a representative of `ξ` and `w` with given values;
* **`p1bu1_exists_fibProj`**: on a surface without nodes, an sc-operator from the fibre blocks to
  the fibre (the closure of the anti-linear forms) which is the identity on the fibre.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The products -/

section Mul

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The product `H^{3+n,δ_n} × H^{2+n',δ_{n'}} → H^{2+n',δ_{n'}}`**, `n' ≤ n + 1`. -/
def p1buC_mul (n n' : ℕ) (h : n' ≤ n + 1) : H (3 + n) (Neck.δ_nonneg δ h0 hmono n) →L[ℝ]
    H (2 + n') (Neck.δ_nonneg δ h0 hmono n') →L[ℝ] H (2 + n') (Neck.δ_nonneg δ h0 hmono n') :=
  (ContinuousLinearMap.compL ℝ _ _ _ (inclH (Neck.δ_nonneg δ h0 hmono n')
    (add_nonneg (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n')) le_rfl
    (le_add_of_nonneg_left (Neck.δ_nonneg δ h0 hmono n)))).comp
      (SobAlg.mulL (by omega : 3 ≤ 3 + n) (by omega : 2 ≤ 2 + n') (by omega : 2 + n' ≤ 3 + n)
        (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n'))

lemma val_p1buC_mul (n n' : ℕ) (h : n' ≤ n + 1) (a : H (3 + n) (Neck.δ_nonneg δ h0 hmono n))
    (b : H (2 + n') (Neck.δ_nonneg δ h0 hmono n')) :
    (H.val (p1buC_mul δ h0 hmono n n' h a b) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun x => H.val a x * H.val b x :=
  SobAlg.val_mulH (by omega : 3 ≤ 3 + n) (by omega : 2 ≤ 2 + n') (by omega : 2 + n' ≤ 3 + n)
    (Neck.δ_nonneg δ h0 hmono n) (Neck.δ_nonneg δ h0 hmono n') a b

end Mul

/-! ## 2. The operator on the levels -/

/-- **The coefficient functions** `g_{ikl}(p, λ, c)`: smooth and vanishing at `0`. -/
structure P1Bu1Coef (A : SectionAtlas (E := E2) sphere3 ncMU) (d K L : ℕ) where
  g : Fin A.nd → Fin K → Fin L →
    (Fin 2 ⊕ Fin d ⊕ Fin (Module.finrank ℝ E2) → ℝ) → ℝ
  cd : ∀ i k l, ContDiff ℝ ∞ (g i k l)
  g0 : ∀ i k l, g i k l 0 = 0

/-- **The inputs of the coefficients**: the parameters `ℝᵈ` and the blocks of a section. -/
abbrev p1buCX (A : SectionAtlas (E := E2) sphere3 ncMU) (d : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) : ScBanach :=
  (ScBanach.const (Fin d → ℝ)).prod (blocks A δ h0 hmono)

section Lvl

variable {E' E'' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [InnerProductSpace ℝ E''] [FiniteDimensional ℝ E'']
  {A : SectionAtlas (E := E2) sphere3 ncMU} {d : ℕ}
  (g : P1Bu1Coef A d (Module.finrank ℝ E'') (Module.finrank ℝ E'))
  (hA : DiscsInCharts A) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

local notation "SA" => blocks A δ h0 hmono
local notation "FI" => fibreBlocks (p1nsCst E' A) δ h0 hmono
local notation "FO" => fibreBlocks (p1nsCst E'' A) δ h0 hmono
local notation "ΛX" => p1buCX A d δ h0 hmono

/-- The inputs `(χ λ, rec_i ξ)` on level `n`. -/
def p1buC_in (n : ℕ) (lam : Fin d → ℝ) (v : (SA) n) (i : Fin A.nd) :
    Fin d ⊕ Fin (Module.finrank ℝ E2) → H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  Sum.elim (fun j => lam j • toHK contDiff_chiP tsupport_chiP (3 + n) (Neck.δ_nonneg δ h0 hmono n))
    (s2recT hA G δ h0 hmono n v i)

/-- The point at which the coefficients are evaluated. -/
def p1buC_pt (n : ℕ) (lam : Fin d → ℝ) (v : (SA) n) (i : Fin A.nd) (x : ℝ × ℝ) :
    Fin 2 ⊕ Fin d ⊕ Fin (Module.finrank ℝ E2) → ℝ :=
  Sum.elim (fun m => s2aPt m x) (Sum.elim (fun j => lam j * chiP x) fun l =>
    H.val ((recOp sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono n v).1 (i, l)) x)

/-- The coefficient `g_{ikl}(p, χ λ, rec_i ξ)` on level `n`. -/
def p1buC_cf (n : ℕ) (lam : Fin d → ℝ) (v : (SA) n) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E'')) (l : Fin (Module.finrank ℝ E')) :
    H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  NcAny.compHVP (by omega : 3 ≤ 3 + n) (Neck.δ_nonneg δ h0 hmono n) (g.cd i k l) (g.g0 i k l)
    (s2aT δ h0 hmono n) (p1buC_in hA G δ h0 hmono n lam v i)

lemma contDiff_p1buC_in (n : ℕ) (i : Fin A.nd) :
    ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (SA) n => p1buC_in hA G δ h0 hmono n q.1 q.2 i := by
  refine contDiff_pi.2 fun o => ?_
  cases o with
  | inl j =>
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).contDiff.comp
      contDiff_fst).smul contDiff_const
  | inr l => exact (contDiff_pi.1 (contDiff_s2recT hA G δ h0 hmono n i) l).comp contDiff_snd

lemma contDiff_p1buC_cf (n : ℕ) (i k l) :
    ContDiff ℝ ∞ fun q : (Fin d → ℝ) × (SA) n => p1buC_cf g hA G δ h0 hmono n q.1 q.2 i k l :=
  (NcAny.contDiff_compHVP _ _ _ _ _).comp (contDiff_p1buC_in hA G δ h0 hmono n i)

lemma coeFn_p1buC_cf (n : ℕ) (lam : Fin d → ℝ) (v : (SA) n) (i k l) :
    (H.val (p1buC_cf g hA G δ h0 hmono n lam v i k l) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      g.g i k l (p1buC_pt hA G δ h0 hmono n lam v i x) := by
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
    (g.cd i k l) (g.g0 i k l) (s2aT δ h0 hmono n) (p1buC_in hA G δ h0 hmono n lam v i),
    coeFn_s2aT δ h0 hmono n, ae_all_iff.2 hs] with x h1 h2 h3
  rw [p1buC_cf, h1]
  congr 1
  funext m
  cases m with
  | inl m => exact h2 m
  | inr o =>
    cases o with
    | inl j => exact h3 j
    | inr l => rfl

lemma p1buC_pt_toBase (n : ℕ) (lam : Fin d → ℝ) (v : (SA) n) (i : Fin A.nd) (x : ℝ × ℝ) :
    p1buC_pt hA G δ h0 hmono n lam v i x =
      p1buC_pt hA G δ h0 hmono 0 lam ((SA).toBase n v) i x := by
  simp only [p1buC_pt, val_recOp_toBase n v]

/-- The disc block `(i, e, k)` on the levels `(n, n')`. -/
def p1buC_blk (n n' : ℕ) (h : n' ≤ n + 1) (lam : Fin d → ℝ) (v : (SA) n) (w : (FI) n')
    (o : Ix (p1nsCst E'' A)) : H (2 + n') (Neck.δ_nonneg δ h0 hmono n') :=
  ∑ l : Fin (Module.finrank ℝ E'), p1buC_mul δ h0 hmono n n' h
    (p1buC_cf g hA G δ h0 hmono n lam v o.1 o.2.2 l) (w.1 (o.1, o.2.1, l))

/-- **The multiplication on the levels `(n, n')`**; `0` on the neck blocks (there are none). -/
def p1buC_L (n n' : ℕ) (h : n' ≤ n + 1) (lam : Fin d → ℝ) (v : (SA) n) (w : (FI) n') : (FO) n' :=
  ((fun o => p1buC_blk g hA G δ h0 hmono n n' h lam v w o),
    (0 : (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E'') =>
      Neck.scCylOff 2 δ h0 hmono) n'))

lemma coeFn_p1buC_blk (n n' : ℕ) (h : n' ≤ n + 1) (lam : Fin d → ℝ) (v : (SA) n) (w : (FI) n')
    (o : Ix (p1nsCst E'' A)) :
    (H.val (p1buC_blk g hA G δ h0 hmono n n' h lam v w o) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p =>
      ∑ l : Fin (Module.finrank ℝ E'), g.g o.1 o.2.2 l (p1buC_pt hA G δ h0 hmono n lam v o.1 p) *
        H.val (w.1 (o.1, o.2.1, l)) p := by
  filter_upwards [s2_coeFn_sumH fun l : Fin (Module.finrank ℝ E') => p1buC_mul δ h0 hmono n n' h
      (p1buC_cf g hA G δ h0 hmono n lam v o.1 o.2.2 l) (w.1 (o.1, o.2.1, l)),
    ae_all_iff.2 fun l : Fin (Module.finrank ℝ E') => val_p1buC_mul δ h0 hmono n n' h
      (p1buC_cf g hA G δ h0 hmono n lam v o.1 o.2.2 l) (w.1 (o.1, o.2.1, l)),
    ae_all_iff.2 fun l : Fin (Module.finrank ℝ E') =>
      coeFn_p1buC_cf g hA G δ h0 hmono n lam v o.1 o.2.2 l] with p h1 h2 h3
  rw [p1buC_blk, h1]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h2 l, h3 l]

/-- **The maps on the levels agree along the inclusions.** -/
theorem p1buC_L_toBase (n n' : ℕ) (h : n' ≤ n + 1) (lam : Fin d → ℝ) (v : (SA) n)
    (w : (FI) n') :
    (FO).toBase n' (p1buC_L g hA G δ h0 hmono n n' h lam v w) =
      p1buC_L g hA G δ h0 hmono 0 0 (by omega) lam ((SA).toBase n v) ((FI).toBase n' w) := by
  have hnn : IsEmpty (Fin A.nn) := isEmpty_neck_of_nodes_empty rfl A
  refine Prod.ext (funext fun o => ?_) (funext fun jk => isEmptyElim (α := Fin A.nn) jk.1)
  apply valCLM_injective (m := 2) (hδ := Neck.δ_nonneg δ h0 hmono 0)
  refine (val_fibre_toBase (A := p1nsCst E'' A) n' _ o).trans (Lp.ext ?_)
  filter_upwards [coeFn_p1buC_blk g hA G δ h0 hmono n n' h lam v w o,
    coeFn_p1buC_blk g hA G δ h0 hmono 0 0 (by omega) lam ((SA).toBase n v)
      ((FI).toBase n' w) o] with p h1 h2
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [p1buC_pt_toBase]
  exact congrArg (fun z : Lp ℝ 2 cyl => g.g o.1 o.2.2 l
    (p1buC_pt hA G δ h0 hmono 0 lam ((SA).toBase n v) o.1 p) * (z : ℝ × ℝ → ℝ) p)
    (val_fibre_toBase (A := p1nsCst E' A) n' w (o.1, o.2.1, l)).symm

/-- **The map on the levels `(n, n')` is `C^∞`.** -/
theorem contDiff_p1buC_L (n n' : ℕ) (h : n' ≤ n + 1) :
    ContDiff ℝ ∞ fun q : ((Fin d → ℝ) × (SA) n) × (FI) n' =>
      p1buC_L g hA G δ h0 hmono n n' h q.1.1 q.1.2 q.2 := by
  refine (contDiff_pi.2 fun o => ContDiff.sum fun l _ => ?_).prodMk contDiff_const
  exact ((p1buC_mul δ h0 hmono n n' h).contDiff.comp
    ((contDiff_p1buC_cf g hA G δ h0 hmono n _ _ _).comp contDiff_fst)).clm_apply
    ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Ix (p1nsCst E' A) => H (2 + n') (Neck.δ_nonneg δ h0 hmono n'))
      (o.1, o.2.1, l)).contDiff.comp (contDiff_fst.comp contDiff_snd))

/-! ## 3. sc-smoothness -/

/-- **The multiplication on level `0`**, a map `(ℝᵈ ⊕ H) ⊕ F → F`. -/
def p1buC_F : ((ΛX).prod (FI)) 0 → (FO) 0 := fun q =>
  p1buC_L g hA G δ h0 hmono 0 0 (by omega) (q.1.1 : Fin d → ℝ) q.1.2 q.2

/-- **The multiplication with the form on level `1`.** -/
def p1buC_F₁ : ((ΛX).prod (FI).shift) 0 → (FO).shift 0 := fun q =>
  p1buC_L g hA G δ h0 hmono 0 1 le_rfl (q.1.1 : Fin d → ℝ) q.1.2 q.2

lemma p1buC_F₁_base (lam : (ΛX) 0) (w : (FI) 1) :
    (FO).toBase 1 (p1buC_F₁ g hA G δ h0 hmono (lam, w)) =
      p1buC_F g hA G δ h0 hmono (lam, (FI).toBase 1 w) :=
  p1buC_L_toBase g hA G δ h0 hmono 0 1 le_rfl _ _ _

lemma p1buC_toBase_X {F : ScBanach} (m : ℕ) (x : ((ΛX).prod F) m) :
    ((ΛX).prod F).toBase m x = (((x.1.1 : Fin d → ℝ), (SA).toBase m x.1.2), F.toBase m x.2) := by
  rw [ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.const_toBase]

/-- **`p1buC_F` has `C^∞` level maps.** -/
theorem lvl_p1buC_F : LacLvl (E := (ΛX).prod (FI)) (F := FO) (p1buC_F g hA G δ h0 hmono) := by
  have hb : ∀ m (x : ((ΛX).prod (FI)) m), (FO).toBase m
      (p1buC_L g hA G δ h0 hmono m m (by omega) (x.1.1 : Fin d → ℝ) x.1.2 x.2) =
        p1buC_F g hA G δ h0 hmono (((ΛX).prod (FI)).toBase m x) := fun m x => by
    rw [p1buC_toBase_X]
    exact p1buC_L_toBase g hA G δ h0 hmono m m _ _ _ _
  refine ⟨fun m x => ⟨_, hb m x⟩, fun m => ?_⟩
  rw [show levelMap (p1buC_F g hA G δ h0 hmono) m = fun x : ((ΛX).prod (FI)) m =>
    p1buC_L g hA G δ h0 hmono m m (by omega) (x.1.1 : Fin d → ℝ) x.1.2 x.2 from
      funext fun x => levelMap_eq_of_toBase_eq (hb m x)]
  exact contDiff_p1buC_L g hA G δ h0 hmono m m (by omega)

/-- **`p1buC_F₁` has `C^∞` level maps.** -/
theorem lvl_p1buC_F₁ :
    LacLvl (E := (ΛX).prod (FI).shift) (F := (FO).shift) (p1buC_F₁ g hA G δ h0 hmono) := by
  have hb : ∀ m (x : ((ΛX).prod (FI).shift) m), (FO).shift.toBase m
      (p1buC_L g hA G δ h0 hmono m (m + 1) le_rfl (x.1.1 : Fin d → ℝ) x.1.2 x.2) =
        p1buC_F₁ g hA G δ h0 hmono (((ΛX).prod (FI).shift).toBase m x) := fun m x => by
    rw [p1buC_toBase_X]
    refine (FO).toBase_injective 1 ?_
    refine ((FO).shift_toBase m _).symm.trans ?_
    refine (p1buC_L_toBase g hA G δ h0 hmono m (m + 1) le_rfl _ _ _).trans ?_
    refine Eq.trans ?_ (p1buC_L_toBase g hA G δ h0 hmono 0 1 le_rfl _ _ _).symm
    congr 1
    exact (FI).shift_toBase m x.2
  refine ⟨fun m x => ⟨_, hb m x⟩, fun m => ?_⟩
  rw [show levelMap (E := (ΛX).prod (FI).shift) (F := (FO).shift)
      (p1buC_F₁ g hA G δ h0 hmono) m = fun x : ((ΛX).prod (FI).shift) m =>
    p1buC_L g hA G δ h0 hmono m (m + 1) le_rfl (x.1.1 : Fin d → ℝ) x.1.2 x.2 from
      funext fun x => levelMap_eq_of_toBase_eq (hb m x)]
  exact contDiff_p1buC_L g hA G δ h0 hmono m (m + 1) le_rfl

/-- **The multiplication is sc-smooth.** -/
theorem p1buC_F_isScSmooth : IsScSmooth univ (p1buC_F g hA G δ h0 hmono) :=
  (lvl_p1buC_F g hA G δ h0 hmono).isScSmooth isOpen_univ

/-- **The multiplication on the `[1]`-parts is sc-smooth.** -/
theorem p1buC_F₁_isScSmooth : IsScSmooth (E := (ΛX).prod (FI).shift) (F := (FO).shift) univ
    (p1buC_F₁ g hA G δ h0 hmono) :=
  (lvl_p1buC_F₁ g hA G δ h0 hmono).isScSmooth isOpen_univ

/-- **The multiplication for given `(λ, ξ)`**, a continuous linear map of the forms. -/
def p1buC_clm (lam : (ΛX) 0) : (FI) 0 →L[ℝ] (FO) 0 :=
  (ContinuousLinearMap.pi fun o : Ix (p1nsCst E'' A) => ∑ l : Fin (Module.finrank ℝ E'),
      (p1buC_mul δ h0 hmono 0 0 (by omega)
        (p1buC_cf g hA G δ h0 hmono 0 (lam.1 : Fin d → ℝ) lam.2 o.1 o.2.2 l)).comp
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Ix (p1nsCst E' A) => H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0))
          (o.1, o.2.1, l)).comp (ContinuousLinearMap.fst ℝ _ _))).prod 0

lemma p1buC_clm_apply (lam : (ΛX) 0) (w : (FI) 0) :
    p1buC_clm g hA G δ h0 hmono lam w = p1buC_F g hA G δ h0 hmono (lam, w) := by
  refine Prod.ext (funext fun o => ?_) rfl
  change (∑ l : Fin (Module.finrank ℝ E'), (p1buC_mul δ h0 hmono 0 0 (by omega)
        (p1buC_cf g hA G δ h0 hmono 0 (lam.1 : Fin d → ℝ) lam.2 o.1 o.2.2 l)).comp
        ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Ix (p1nsCst E' A) => H (2 + 0) (Neck.δ_nonneg δ h0 hmono 0))
          (o.1, o.2.1, l)).comp (ContinuousLinearMap.fst ℝ _ _))) w = _
  erw [_root_.sum_apply]
  rfl

variable {g hA G δ h0 hmono}

/-- **The disc blocks of the multiplication** at a representative `v` of `ξ`: on the closed disc
the coefficients are evaluated at `(p, λ, cU_i ξ)`, off it the blocks vanish when those of the
form do. -/
theorem p1buC_blk_pt {ξ : Section E2 sphere3} {v : (SA) 0} (hr : IsRep ξ v) (lam : Fin d → ℝ)
    {w : (FI) 0} {f : Fin A.nd → Fin 2 → Fin (Module.finrank ℝ E') → ℝ × ℝ → ℝ}
    (hw : ∀ i e l, (H.val (w.1 (i, e, l)) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun p => discCut p * f i e l p)
    (i : Fin A.nd) (e : Fin 2) (k : Fin (Module.finrank ℝ E'')) :
    (H.val ((p1buC_F g hA G δ h0 hmono (((lam, v) : (ΛX) 0), w)).1 (i, e, k)) : ℝ × ℝ → ℝ)
      =ᵐ[cyl] fun p => discCut p * ∑ l : Fin (Module.finrank ℝ E'),
        g.g i k l (Sum.elim (fun m => s2aPt m p) (Sum.elim lam fun l => cU A i l ξ p)) *
          f i e l p := by
  filter_upwards [coeFn_p1buC_blk g hA G δ h0 hmono 0 0 (by omega) lam v w (i, e, k),
    ae_all_iff.2 fun l => recOp_rep sphere3_chartsOnto contMDiff_ncMU hA G δ h0 hmono hr i l,
    ae_all_iff.2 fun l => hw i e l, ae_disc_or_ext] with x h1 h2 h3 h4
  refine h1.trans ?_
  simp only [h3]
  rcases h4 with ⟨-, hxD | hxE⟩
  · have hxc : x ∈ closedDisc := discD_sub_closedDisc hxD
    have hy : p1buC_pt hA G δ h0 hmono 0 lam v i x =
        Sum.elim (fun m => s2aPt m x) (Sum.elim lam fun l => cU A i l ξ x) := by
      simp only [p1buC_pt, h2, chiP_eq_one hxc, one_mul, mul_one]
      rfl
    rw [hy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  · have hcl := not_mem_closedDisc_of_extD hxE
    simp only [discCut_eq_zero hcl, zero_mul, mul_zero, Finset.sum_const_zero]

end Lvl

/-! ## 4. The projection onto the fibre -/

section Proj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q}
variable (hX : X.nodes = ∅) (hT : ChartsOnto X) (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

include hX hT hu in
/-- **A projection of the blocks onto the fibre**: on a surface without nodes, for every atlas
whose discs lie in the charts of `Q`, an sc-operator from the fibre blocks to the fibre over `u`
(the closure of the representatives of the anti-linear forms) which is the identity on the
fibre: half of `ξ + J ∘ ξ ∘ j` of the transferred blocks. -/
theorem p1bu1_exists_fibProj (J : AlmostComplexStructure E Q)
    (A : SectionAtlas (E := E) X u) (hA : DiscsInCharts A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) (hF : FormsDense J A δ h0 hmono) :
    ∃ P : ScOperator (fibreBlocks A δ h0 hmono) (fibreSc J A δ h0 hmono hF),
      ∀ w (hw : w ∈ fibreSpace J A δ h0 hmono), P 0 w = ⟨w, hw⟩ := by
  obtain ⟨ρ, hρ⟩ := exists_partition hX hT A
  have hρ' : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j) := hρ
  choose D hDK hDψ using fun (i j : Fin A.nd) =>
    exists_chartChange hT (ρ := ρ j) (z := A.center i) (A.ε_pos i).ne' (A.ε_pos j).ne' (hρ' j)
  have hcG : ∀ o t, ContDiff ℝ ∞ (aForm A A (fun j => ρ j) o t) :=
    fun o t => contDiff_aForm hT hu hA (fun j => ρ j) hρ' o t
  have hsG : ∀ o t, tsupport (aForm A A (fun j => ρ j) o t) ⊆ (D o.1 t.1).K :=
    fun o t => (tsupport_aForm hT (fun j => ρ j) o t).trans (hDK o.1 t.1).symm.subset
  have hcP : ∀ o t, ContDiff ℝ ∞ (aPU J A o t) := fun o t => contDiff_aPU J hT hu hA o t
  have hsP : ∀ o t, tsupport (aPU J A o t) ⊆ ((fun _ _ => idCC) o t : ChartChange).K :=
    fun o t => tsupport_aPU J o t
  have hnn := isEmpty_neck_of_nodes_empty hX A
  set G := fTOp δ h0 hmono D (aForm A A fun j => ρ j) hcG hsG with hG
  set P := fOp δ h0 hmono (fun _ _ => idCC) (aPU J A) hcP hsP (srcP A) with hP
  set Φ : ∀ n, (fibreBlocks A δ h0 hmono) n →L[ℝ] (fibreBlocks A δ h0 hmono) n :=
    fun n => (1 / 2 : ℝ) • (G n + (P n).comp (G n)) with hΦ
  have hΦb : ∀ n v, (fibreBlocks A δ h0 hmono).toBase n (Φ n v) =
      Φ 0 ((fibreBlocks A δ h0 hmono).toBase n v) := by
    intro n v
    simp only [hΦ, FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      ContinuousLinearMap.comp_apply, map_smul, map_add, hG, hP, toBase_fOp _ _ _ _ _ hnn,
      toBase_fTOp _ _ _ _ hnn]
  have hrep : ∀ ξ v, IsFormRep ξ (G 0 v) → IsFormRep (projU J u ξ) (Φ 0 v) := fun ξ v hv =>
    (hv.add (PU_rep J hT hnn hcP hsP hv)).smul (1 / 2 : ℝ)
  have hfix : ∀ v ∈ formsSub J A δ h0 hmono, Φ 0 v = v := by
    rintro v ⟨ξ, ha, hv⟩
    have hp : projU J u ξ = ξ := funext fun y => projU_of_mem J (ha y (by rw [hX]; simp))
    have h := hrep ξ v (fTOp_isFormRep hT hρ' hDK hDψ hcG hsG hnn hv)
    rw [hp] at h
    exact h.unique hv
  have htest : ∀ w : (fibreBlocks A δ h0 hmono) 0,
      (∀ o, ∃ φ, ∃ hφ : IsTest φ, w.1 o = toH (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ) →
        Φ 0 w ∈ formsSub J A δ h0 hmono := by
    intro w hw
    choose φ hφ hwφ using hw
    have hG' : IsFormRep (fun y => ∑ j, ρ j y • testFormU A φ j y) (G 0 w) := by
      refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
      refine (fT_ae hT hρ' hDK hDψ hcG hsG (fun j => testFormU A φ j) (fun o t => ?_)
        (i, d, k)).trans (Eventually.of_forall fun x =>
          (formDiscRep_sumU (fun j => ρ j) _ i d k x).symm)
      refine (ChartChange.comp_congr (hsG o t) (f' := φ t) (by
        rw [hwφ t]; exact MemLp.coeFn_toLp ((hφ _).memLp 2))).trans
        (Eventually.of_forall fun x => ?_)
      change aForm A A (fun j => ρ j) o t x * φ t ((D o.1 t.1).ψ x) =
        aForm A A (fun j => ρ j) o t x *
          formDiscRep A t.1 t.2.1 t.2.2 (testFormU A φ t.1) ((D o.1 t.1).ψ x)
      by_cases hx : aForm A A (fun j => ρ j) o t x = 0
      · rw [hx, zero_mul, zero_mul]
      have hxK : x ∈ pieceK (ρ t.1) (A.center o.1) (A.ε o.1) :=
        tsupport_aForm hT _ o t (subset_tsupport _ hx)
      have hxD := pieceK_sub (hρ' t.1) hxK
      rw [hDψ o.1 t.1 x ((hDK o.1 t.1).symm ▸ hxK),
        formDiscRep_testFormU hT φ t.1 t.2.1 t.2.2 (discCut_pos (pieceDom_sub hxD).2).ne']
    exact ⟨projU J u _, fun y _ => projU_mem J _ y, hrep _ w hG'⟩
  let T : Set ((fibreBlocks A δ h0 hmono) 0) :=
    (univ.pi fun _ => {g : (Neck.scCylOff 2 δ h0 hmono) 0 |
      ∃ φ, ∃ hφ : IsTest φ, g = toH (2 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ}) ×ˢ univ
  have hd : Dense T :=
    (dense_pi univ fun _ _ => dense_test (2 + 0) (Neck.δ_nonneg δ h0 hmono 0)).prod dense_univ
  have hmem : ∀ w, Φ 0 w ∈ fibreSpace J A δ h0 hmono := by
    intro w
    have h1 : Φ 0 w ∈ closure (Φ 0 '' T) :=
      image_closure_subset_closure_image (Φ 0).continuous ⟨w, hd w, rfl⟩
    refine closure_minimal (image_subset_iff.2 fun w hw => ?_)
      (isClosed_fibreSpace J A δ h0 hmono) h1
    exact formsSub_le J A δ h0 hmono (htest w fun o => hw.1 o (mem_univ _))
  have hfixF : ∀ v ∈ fibreSpace J A δ h0 hmono, Φ 0 v = v := by
    intro v hv
    have hv' : v ∈ closure (formsSub J A δ h0 hmono : Set ((fibreBlocks A δ h0 hmono) 0)) := by
      rw [← Submodule.topologicalClosure_coe]; exact hv
    exact (show EqOn (Φ 0) id (formsSub J A δ h0 hmono : Set _) from fun v hv => hfix v hv).closure
      (Φ 0).continuous continuous_id hv'
  have hml : ∀ n v, Φ n v ∈ (fibreBlocks A δ h0 hmono).levelSub (fibreSpace J A δ h0 hmono) n :=
    fun n v => by
      rw [ScBanach.mem_levelSub, hΦb]
      exact hmem _
  refine ⟨{ lvl := fun n => (Φ n).codRestrict _ (hml n), incl_comm := fun n x => ?_ },
    fun w hw => Subtype.ext (hfixF w hw)⟩
  apply Subtype.ext
  change (fibreBlocks A δ h0 hmono).incl n (Φ (n + 1) x) =
    Φ n ((fibreBlocks A δ h0 hmono).incl n x)
  refine (fibreBlocks A δ h0 hmono).toBase_injective n ?_
  rw [hΦb]
  exact hΦb (n + 1) x

end Proj

/-! ## 5. The hypotheses are met -/

/-- **The hypotheses of `p1buC_blk_pt` and of `p1bu1_exists_fibProj` are met**: `ξ = 0`, `v = 0`,
`w = 0`, `f = 0`; and the smooth forms over `u = id` are dense. -/
theorem p1bu1_coef_witness (A : SectionAtlas (E := E2) sphere3 ncMU) (hA : DiscsInCharts A)
    (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    IsRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) (0 : Section E2 sphere3) 0 ∧
      FormsDense jStd A δ h0 hmono :=
  ⟨isRep_zero, ncM_formsDense δ h0 hmono jStd A hA⟩

end GWMemoir
