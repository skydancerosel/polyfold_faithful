import SFT.Filler.AntiGluing
import GWMemoir.NeckNegSpaces

/-!
# The filler: agreement on the retract, the zero set, and the linearization

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, Definition 3.1.4; *Applications of Polyfold Theory I*, Proposition 4.12
(a node); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11, §18.3 (a periodic orbit).

`N : NeckData`, `p ∈ D ∩ C`.  On the infinite cylinder let `D_p = ∂_s + J ∂_t + S` and
`T_e(u, c) = D_p u - 2 β'(s - e) ∑ c_i X_i`, which is `D_p(u + (1 - 2β(s - e)) ∑ c_i X_i)` if `J ∂_t X_i + S X_i = 0`.

* `N.IsoAt p`: **the statement (F)**: on every level `m`, `(u, c) ↦ T_0(u, c)` is a bijection of
  `H^{ℓ+1+m,δ_m}(ℝ × S¹, ℝ^ι) × ℝ^κ` onto `H^{ℓ+m,δ_m}(ℝ × S¹, ℝ^ι)`.  This is the form of `SFT.Fredholm.dIsoA`.
* **`antiL_dcOp`**: `⊖̂_a (D_p h + c_p h) = T_{R/2}(⊖̂_a h, λ(p, h))`.
* **`fillOp_eq`**: `G_p h = wedL (T_{R/2}(⊖̂_a h, λ(p, h)))`: the filler is `D_p` applied to the anti-glued map with antipodal constants.
* **`fillOp_projOp`**: `G_p ∘ π_p = 0`; **`rhoOp_fillOp`**: `π̂_a ∘ G_p = 0`;
  **`projOp_eq_self_of_fillOp`**: under (F), `G_p h = 0` implies `π_p h = h`;
  **`N.fillEquiv`**: under (F), `G_p : ker π_p → ker π̂_a` is a linear isomorphism, on every level, for every `p ∈ D ∩ C`, `a(p) = 0` included.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck GWMemoir.NeckNeg SFT.Orbit

noncomputable section

namespace SFT.Filler

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-! ## 1. `∂_s + J ∂_t + S` on representatives -/

section Reps

/-- `∂_s : H^{ℓ+1+m,d} → H^{ℓ+m,d}`. -/
def dsC (ℓ m : ℕ) {d : ℝ} (hd : 0 ≤ d) : H (ℓ + 1 + m) hd →L[ℝ] H (ℓ + m) hd :=
  (dsH (ℓ + m) hd).comp (inclH hd hd (by omega : ℓ + m + 1 ≤ ℓ + 1 + m) le_rfl)

/-- `∂_t : H^{ℓ+1+m,d} → H^{ℓ+m,d}`. -/
def dtC (ℓ m : ℕ) {d : ℝ} (hd : 0 ≤ d) : H (ℓ + 1 + m) hd →L[ℝ] H (ℓ + m) hd :=
  (dtH (ℓ + m) hd).comp (inclH hd hd (by omega : ℓ + m + 1 ≤ ℓ + 1 + m) le_rfl)

/-- The inclusion `H^{ℓ+1+m,d} → H^{ℓ+m,d}`. -/
def inC (ℓ m : ℕ) {d : ℝ} (hd : 0 ≤ d) : H (ℓ + 1 + m) hd →L[ℝ] H (ℓ + m) hd := inclH hd hd (by omega : ℓ + m ≤ ℓ + 1 + m) le_rfl

variable {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {d : ℝ} {hd : 0 ≤ d} (m : ℕ)

lemma dsC_mulHL {χ : ℝ → ℝ} (h1 : Mult (ℓ + 1 + m) χ) (h2 : Mult (ℓ + m) χ) (h' : Mult (ℓ + m) (deriv χ)) (u : H (ℓ + 1 + m) hd) :
    dsC ℓ m hd (mulHL χ h1 u) = mulHL (deriv χ) h' (inC ℓ m hd u) + mulHL χ h2 (dsC ℓ m hd u) := by
  have h3 : Mult (ℓ + m + 1) χ := ⟨h1.smooth, by obtain ⟨C, hC⟩ := h1.2; exact ⟨C, fun i hi => hC i (by omega)⟩⟩
  change dsH (ℓ + m) hd (inclH _ _ _ _ (mulHL χ h1 u)) = _
  rw [inclH_mulHL _ _ h1 h3, dsH_mulHL h3 h2 h']
  rfl

lemma dtC_mulHL {χ : ℝ → ℝ} (h1 : Mult (ℓ + 1 + m) χ) (h2 : Mult (ℓ + m) χ) (u : H (ℓ + 1 + m) hd) :
    dtC ℓ m hd (mulHL χ h1 u) = mulHL χ h2 (dtC ℓ m hd u) := by
  have h3 : Mult (ℓ + m + 1) χ := ⟨h1.smooth, by obtain ⟨C, hC⟩ := h1.2; exact ⟨C, fun i hi => hC i (by omega)⟩⟩
  change dtH (ℓ + m) hd (inclH _ _ _ _ (mulHL χ h1 u)) = _
  rw [inclH_mulHL _ _ h1 h3, dtH_mulHL h3 h2]
  rfl

lemma inC_mulHL {χ : ℝ → ℝ} (h1 : Mult (ℓ + 1 + m) χ) (h2 : Mult (ℓ + m) χ) (u : H (ℓ + 1 + m) hd) :
    inC ℓ m hd (mulHL χ h1 u) = mulHL χ h2 (inC ℓ m hd u) := inclH_mulHL _ _ h1 h2 u

lemma dsC_shH (R ϑ : ℝ) (u : H (ℓ + 1 + m) hd) : dsC ℓ m hd (shH R ϑ u) = shH R ϑ (dsC ℓ m hd u) := by
  change dsH (ℓ + m) hd (inclH _ _ _ _ (shH R ϑ u)) = _
  rw [inclH_shH, dsH_shH]; rfl

lemma dtC_shH (R ϑ : ℝ) (u : H (ℓ + 1 + m) hd) : dtC ℓ m hd (shH R ϑ u) = shH R ϑ (dtC ℓ m hd u) := by
  change dtH (ℓ + m) hd (inclH _ _ _ _ (shH R ϑ u)) = _
  rw [inclH_shH, dtH_shH]; rfl

lemma inC_shH (R ϑ : ℝ) (u : H (ℓ + 1 + m) hd) : inC ℓ m hd (shH R ϑ u) = shH R ϑ (inC ℓ m hd u) := inclH_shH _ _ R ϑ u

variable (J S : LoopMat P ι ι) (p : P)

/-- **`D u = ∂_s u + J ∂_t u + S u`** on the infinite cylinder. -/
def DT (u : ι → H (ℓ + 1 + m) hd) (i : ι) : H (ℓ + m) hd :=
  dsC ℓ m hd (u i) + (mulT (by omega) J p (fun l => dtC ℓ m hd (u l)) i + mulT (by omega) S p (fun l => inC ℓ m hd (u l)) i)

lemma DT_add (u v : ι → H (ℓ + 1 + m) hd) (i : ι) : DT hℓ m J S p (u + v) i = DT hℓ m J S p u i + DT hℓ m J S p v i := by
  have hk : 2 ≤ ℓ + m := by omega
  have e1 := congrFun (mulT_add hk J p (fun l => dtC ℓ m hd (u l)) fun l => dtC ℓ m hd (v l)) i
  have e2 := congrFun (mulT_add hk S p (fun l => inC ℓ m hd (u l)) fun l => inC ℓ m hd (v l)) i
  have e3 : (fun l => dtC ℓ m hd ((u + v) l)) = (fun l => dtC ℓ m hd (u l)) + fun l => dtC ℓ m hd (v l) := funext fun l => map_add _ _ _
  have e4 : (fun l => inC ℓ m hd ((u + v) l)) = (fun l => inC ℓ m hd (u l)) + fun l => inC ℓ m hd (v l) := funext fun l => map_add _ _ _
  rw [DT, e3, e4, e1, e2, Pi.add_apply, map_add, DT, DT, Pi.add_apply, Pi.add_apply]
  abel

lemma DT_mulHL {χ : ℝ → ℝ} (h1 : Mult (ℓ + 1 + m) χ) (h2 : Mult (ℓ + m) χ) (h' : Mult (ℓ + m) (deriv χ)) (u : ι → H (ℓ + 1 + m) hd)
    (i : ι) : DT hℓ m J S p (fun l => mulHL χ h1 (u l)) i = mulHL (deriv χ) h' (inC ℓ m hd (u i)) + mulHL χ h2 (DT hℓ m J S p u i) := by
  have hk : 2 ≤ ℓ + m := by omega
  have e1 := congrFun (mulT_mulHL hk J p h2 fun l => dtC ℓ m hd (u l)) i
  have e2 := congrFun (mulT_mulHL hk S p h2 fun l => inC ℓ m hd (u l)) i
  rw [DT, dsC_mulHL m h1 h2 h']
  simp only [dtC_mulHL m h1 h2, inC_mulHL m h1 h2]
  rw [e1, e2, DT, map_add, map_add, add_assoc]

lemma DT_shH {J' S' : LoopMat P ι ι} {ϑ : ℝ} (hJ : ∀ j i t, J.B j i (p, t) = J'.B j i (p, t - ϑ))
    (hS : ∀ j i t, S.B j i (p, t) = S'.B j i (p, t - ϑ)) (R : ℝ) (u : ι → H (ℓ + 1 + m) hd) (i : ι) :
    DT hℓ m J S p (fun l => shH R ϑ (u l)) i = shH R ϑ (DT hℓ m J' S' p u i) := by
  have hk : 2 ≤ ℓ + m := by omega
  have e1 := congrFun (mulT_shH hk J p hJ R fun l => dtC ℓ m hd (u l)) i
  have e2 := congrFun (mulT_shH hk S p hS R fun l => inC ℓ m hd (u l)) i
  rw [DT, dsC_shH]
  simp only [dtC_shH, inC_shH]
  rw [e1, e2, DT, map_add, map_add]

end Reps

/-- `D_p` on representatives. -/
lemma dbarOp_π {I : Set ℝ} {E F : ScBanach} {M : SobModel I E} {K : SobModel I F} (h : DerivPair M K) (J S : LoopMat P ι ι) (p : P) (m : ℕ)
    (u : ι → H (M.k m) (M.δ_nonneg m)) : dbarOp h J S p m (fun i => M.π m (u i)) = fun i => K.π m (h.dsT m (u i) +
      (mulT (h.two_le m) J p (fun l => h.dtT m (u l)) i + mulT (h.two_le m) S p (fun l => h.inclT m (u l)) i)) := by
  have e1 : ∀ i, dsOp h m (M.π m (u i)) = K.π m (h.dsT m (u i)) := fun i => dsOp_π h m (u i)
  have e2 : (fun i => dtOp h m (M.π m (u i))) = fun i => K.π m (h.dtT m (u i)) := funext fun i => dtOp_π h m (u i)
  have e3 : (fun i => inOp h m (M.π m (u i))) = fun i => K.π m (h.inclT m (u i)) := funext fun i => inOp_π h m (u i)
  have e4 := J.op_π p K h.two_le m fun l => h.dtT m (u l)
  have e5 := S.op_π p K h.two_le m fun l => h.inclT m (u l)
  funext i
  change dsOp h m (M.π m (u i)) + (J.op K h.two_le p m (fun i => dtOp h m (M.π m (u i))) i +
    S.op K h.two_le p m (fun i => inOp h m (M.π m (u i))) i) = _
  rw [e1, e2, e3, e4, e5, map_add, map_add]

/-! ## 2. The operator on the infinite cylinder and the statement (F) -/

namespace NeckData

variable [DecidableEq κ] (N : NeckData P ι κ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

include hβ in
lemma _root_.SFT.Filler.isTest_deriv (e : ℝ) : IsTest fun x : ℝ × ℝ => deriv β (x.1 - e) := by
  have h := (isStep_deriv hβ).translate e
  refine isTest_of_s (χ := fun s => deriv β (s - e)) (R := 1 + |e|) h.smooth fun s hs => ?_
  rcases le_abs.1 hs with h' | h'
  · exact h.right s h'
  · exact h.left s (by linarith)

/-- The function `β'(s - e)` in `H^{k,d}(ℝ × S¹)`. -/
def _root_.SFT.Filler.bump (e : ℝ) (k : ℕ) {d : ℝ} (hd : 0 ≤ d) : H k hd := toH k hd (isTest_deriv hβ e)

/-- **`T_e(u, c) = D_p u - 2 β'(s - e) ∑ c_i X_i`** on the level `m`. -/
def cylOp (e : ℝ) (p : P) (m : ℕ) (y : Cyl (ℓ + 1) δ h0 hmono ι m × (κ → ℝ)) : Cyl ℓ δ h0 hmono ι m := fun i =>
  DT hℓ m N.Jx N.Sx p y.1 i - mulT (by omega) N.Xx p (fun j => (2 * y.2 j) • bump hβ e (ℓ + m) (δ_nonneg δ h0 hmono m)) i

/-- **The statement (F)** at the parameter `p`: `D_p` is an isomorphism, on every level, from the maps with antipodal asymptotic
constants `∑ c_i X_i`, `-∑ c_i X_i` onto the maps without constants. -/
def IsoAt (p : P) : Prop := ∀ m, Function.Bijective (N.cylOp hℓ δ h0 hmono hβ 0 p m)

variable {δ h0 hmono}

/-- The translation by `e` in `s` transforms `T_0` into `T_e`. -/
lemma cylOp_shift (e : ℝ) (p : P) (m : ℕ) (y : Cyl (ℓ + 1) δ h0 hmono ι m × (κ → ℝ)) :
    N.cylOp hℓ δ h0 hmono hβ e p m (fun i => shH e 0 (y.1 i), y.2) = fun i => shH e 0 (N.cylOp hℓ δ h0 hmono hβ 0 p m y i) := by
  funext i
  have hk : 2 ≤ ℓ + m := by omega
  have e1 := DT_shH hℓ m N.Jx N.Sx p (J' := N.Jx) (S' := N.Sx) (ϑ := 0) (fun _ _ t => by rw [sub_zero]) (fun _ _ t => by rw [sub_zero]) e y.1 i
  have e2 := congrFun (mulT_shH hk N.Xx p (B' := N.Xx) (ϑ := 0) (fun _ _ t => by rw [sub_zero]) e
    fun j => (2 * y.2 j) • bump hβ 0 (ℓ + m) (δ_nonneg δ h0 hmono m)) i
  have e3 : shH e 0 (bump hβ 0 (ℓ + m) (δ_nonneg δ h0 hmono m)) = bump hβ e (ℓ + m) (δ_nonneg δ h0 hmono m) := H_ext (by
    have hq := (measurePreserving_shT e 0).quasiMeasurePreserving
    filter_upwards [val_shH e 0 (bump hβ 0 (ℓ + m) (δ_nonneg δ h0 hmono m)),
      hq.ae (Neck.val_toH (m := ℓ + m) (hδ := δ_nonneg δ h0 hmono m) (isTest_deriv hβ 0)),
      Neck.val_toH (m := ℓ + m) (hδ := δ_nonneg δ h0 hmono m) (isTest_deriv hβ e)] with y a b c
    refine a.trans (b.trans (c.trans ?_).symm)
    simp only [Neck.shT, sub_zero])
  simp only [map_smul, e3] at e2
  change DT hℓ m N.Jx N.Sx p (fun i => shH e 0 (y.1 i)) i - mulT hk N.Xx p (fun j => (2 * y.2 j) • bump hβ e (ℓ + m) _) i = _
  rw [e1, e2, ← map_sub]; rfl

include hβ in
/-- (F) holds for all translated cut-offs. -/
theorem IsoAt.shift {p : P} (h : N.IsoAt hℓ δ h0 hmono hβ p) (e : ℝ) (m : ℕ) : Function.Bijective (N.cylOp hℓ δ h0 hmono hβ e p m) := by
  have h1 : ∀ k, Function.Bijective fun u : ι → H k (δ_nonneg δ h0 hmono m) => fun i => shH e 0 (u i) := fun k => by
    refine Function.bijective_iff_has_inverse.2 ⟨fun u i => shH (-e) (-0) (u i), fun u => funext fun i => shH_shH e 0 (u i),
      fun u => funext fun i => shH_shH' e 0 (u i)⟩
  have h2 : N.cylOp hℓ δ h0 hmono hβ e p m ∘ (Prod.map (fun u : ι → H (ℓ + 1 + m) (δ_nonneg δ h0 hmono m) => fun i => shH e 0 (u i)) id) =
      (fun u : ι → H (ℓ + m) (δ_nonneg δ h0 hmono m) => fun i => shH e 0 (u i)) ∘ N.cylOp hℓ δ h0 hmono hβ 0 p m :=
    funext fun y => N.cylOp_shift hℓ hβ e p m y
  have h3 := (h1 (ℓ + m)).comp (h m)
  rw [← h2] at h3
  exact (Function.Bijective.of_comp_iff _ ((h1 (ℓ + 1 + m)).prodMap Function.bijective_id)).1 h3

lemma cylOp_zero (e : ℝ) (p : P) (m : ℕ) : N.cylOp hℓ δ h0 hmono hβ e p m 0 = 0 := by
  funext i
  have hk : 2 ≤ ℓ + m := by omega
  have e1 := DT_add (hd := δ_nonneg δ h0 hmono m) hℓ m N.Jx N.Sx p 0 0 i
  rw [add_zero] at e1
  have e2 := congrFun (mulT_smul (hδ := δ_nonneg δ h0 hmono m) hk N.Xx p 0 0) i
  rw [zero_smul, zero_smul] at e2
  change DT hℓ m N.Jx N.Sx p 0 i - mulT hk N.Xx p (fun j => (2 * (0 : ℝ)) • bump hβ e (ℓ + m) _) i = 0
  simp only [mul_zero, zero_smul]
  rw [left_eq_add.1 e1, zero_sub, neg_eq_zero]
  exact e2

/-! ## 3. The filler in the coordinates of the anti-gluing -/

lemma _root_.SFT.Filler.shH_mulHL' {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {χ χ' : ℝ → ℝ} (h : Mult k χ) (h' : Mult k χ') (R ϑ : ℝ)
    (he : ∀ s, χ (s - R) = χ' s) (w : H k hd) : shH R ϑ (mulHL χ h w) = mulHL χ' h' (shH R ϑ w) := H_ext (by
  have hq := (measurePreserving_shT R ϑ).quasiMeasurePreserving
  filter_upwards [val_shH R ϑ (mulHL χ h w), hq.ae (val_mulHL χ h w), val_mulHL χ' h' (shH R ϑ w), val_shH R ϑ w] with y a b c e
  refine a.trans (b.trans (c.trans ?_).symm)
  simp only [e, Neck.shT, he])

include hβ in
lemma _root_.SFT.Filler.deriv_neg_cut (s : ℝ) : deriv β (-s) = deriv β s := by
  have h1 : β = fun s => 1 - β (-s) := funext fun s => by linarith [hβ.symm s]
  have h2 := congrArg (fun f => deriv f s) h1
  simp only [deriv_const_sub, deriv_comp_neg, neg_neg] at h2
  exact h2.symm

lemma _root_.SFT.Filler.mulHL_congr {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {χ χ' : ℝ → ℝ} (e : χ = χ') (h : Mult k χ) (h' : Mult k χ') (w : H k hd) :
    mulHL χ h w = mulHL χ' h' w := by subst e; rfl

lemma _root_.SFT.Filler.cut_ident {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (R ϑ : ℝ) (u v : H k hd) :
    mulHL _ (m5 hβ R k) (-(mulHL _ ((isStep_deriv hβ).mult_shift (R / 2) k) u +
        mulHL _ ((isStep_deriv hβ).mult_shift (R / 2) k) (shH R ϑ v))) +
      mulHL _ (m1 hβ R k) (shH R ϑ (mulHL _ ((isStep_deriv hβ).mult_refl (R / 2) k) v +
        mulHL _ ((isStep_deriv hβ).mult_refl (R / 2) k) (shH (-R) (-ϑ) u))) =
    mulHL _ ((isStep_deriv hβ).mult_shift (R / 2) k) u + mulHL _ ((isStep_deriv hβ).mult_shift (R / 2) k) (shH R ϑ v) := by
  have hs : ∀ w : H k hd, shH R ϑ (mulHL _ ((isStep_deriv hβ).mult_refl (R / 2) k) w) =
      mulHL _ ((isStep_deriv hβ).mult_shift (R / 2) k) (shH R ϑ w) :=
    fun w => shH_mulHL' _ _ _ _ (fun s => by rw [← deriv_neg_cut hβ]; congr 1; ring) w
  have key : ∀ w : H k hd, mulHL _ (m1 hβ R k) (mulHL _ ((isStep_deriv hβ).mult_shift (R / 2) k) w) =
      mulHL _ ((isStep_deriv hβ).mult_shift (R / 2) k) w +
        mulHL _ (m5 hβ R k) (mulHL _ ((isStep_deriv hβ).mult_shift (R / 2) k) w) := fun w => H_ext (by
    set w' := mulHL _ ((isStep_deriv hβ).mult_shift (R / 2) k) w
    filter_upwards [val_mulHL _ (m1 hβ R k) w', val_mulHL _ (m5 hβ R k) w', val_add_ae w' (mulHL _ (m5 hβ R k) w')]
      with y a b c
    refine a.trans (c.trans ?_).symm
    rw [show H.val (mulHL _ (m5 hβ R k) w') y = _ from b]
    change H.val w' y + _ * H.val w' y = _ * H.val w' y
    ring)
  rw [map_add (shH R ϑ), hs, hs, shH_shH', map_add, key, key, map_neg, map_add]
  abel

/-- The pair `(-β'(s - R/2) z, β'(-s' - R/2) z)` on representatives. -/
lemma sgn_ct_pr {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 4) (m : ℕ) (u v : Cyl ℓ δ h0 hmono ι m) (z : (pairSc ℓ δ h0 hmono ι) m) :
    sgnOp δ h0 hmono m (ctOp ℓ δ h0 hmono (isStep_deriv hβ) a m (pr m u v) + (-1 : ℝ) • z) =
      pr m (fun i => -(mulHL _ ((isStep_deriv hβ).mult_shift (glLength a / 2) (ℓ + m)) (u i) +
          mulHL _ ((isStep_deriv hβ).mult_shift (glLength a / 2) (ℓ + m)) (shH (glLength a) (glTwist a) (v i))))
        (fun i => mulHL _ ((isStep_deriv hβ).mult_refl (glLength a / 2) (ℓ + m)) (v i) +
          mulHL _ ((isStep_deriv hβ).mult_refl (glLength a / 2) (ℓ + m)) (shH (-glLength a) (-glTwist a) (u i))) + (z.1, -z.2) := by
  have hr : ‖a‖ < stepRad 1 := ha'.trans_le (quarter_le_stepRad (by norm_num))
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have e1 := cutPP_mk (h0 := h0) (hmono := hmono) (isStep_deriv hβ) ha m (u i)
    have e2 := cutPN_mk (h0 := h0) (hmono := hmono) (isStep_deriv hβ) ha hr m (v i)
    change (-1 : ℝ) • ((cutPP ℓ δ h0 hmono (isStep_deriv hβ) a m (qPo ℓ δ h0 hmono m (u i)) +
      cutPN ℓ δ h0 hmono (isStep_deriv hβ) a m (qNo ℓ δ h0 hmono m (v i))) + (-1 : ℝ) • z.1 i) = qPo ℓ δ h0 hmono m _ + z.1 i
    rw [e1, e2, map_neg, map_add]
    module
  · have e1 := cutNN_mk (h0 := h0) (hmono := hmono) (isStep_deriv hβ) ha m (v i)
    have e2 := cutNP_mk (h0 := h0) (hmono := hmono) (isStep_deriv hβ) ha hr m (u i)
    change (cutNN ℓ δ h0 hmono (isStep_deriv hβ) a m (qNo ℓ δ h0 hmono m (v i)) +
      cutNP ℓ δ h0 hmono (isStep_deriv hβ) a m (qPo ℓ δ h0 hmono m (u i))) + (-1 : ℝ) • z.2 i = qNo ℓ δ h0 hmono m _ + (-z.2) i
    rw [e1, e2, map_add, neg_one_smul]; rfl

section Fixed

variable {p : P} (hp : p ∈ N.D ∩ N.C) (ha : N.a p ≠ 0)

lemma dOp_pr (m : ℕ) (u v : Cyl (ℓ + 1) δ h0 hmono ι m) : N.dOp hℓ δ h0 hmono p m (pr m u v) =
    pr m (DT hℓ m N.Jx N.Sx p u) (DT hℓ m N.Jy N.Sy p v) :=
  Prod.ext (dbarOp_π (dpP hℓ δ h0 hmono) N.Jx N.Sx p m u) (dbarOp_π (dpN hℓ δ h0 hmono) N.Jy N.Sy p m v)

lemma inPair_pr (m : ℕ) (u v : Cyl (ℓ + 1) δ h0 hmono ι m) : inPair hℓ δ h0 hmono m (pr m u v) =
    pr m (fun i => inC ℓ m _ (u i)) (fun i => inC ℓ m _ (v i)) :=
  Prod.ext (funext fun i => inOp_π (dpP hℓ δ h0 hmono) m (u i)) (funext fun i => inOp_π (dpN hℓ δ h0 hmono) m (v i))

include hp ha in
/-- The terms with `β'`: `⊖̂_a (-β'(u + v), β'(u + v)) = β'(s - R/2)(u + v)`. -/
lemma antiL_cut (m : ℕ) (u v : Cyl ℓ δ h0 hmono ι m) (i : ι) : antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m (pr (h0 := h0) (hmono := hmono) m
      (fun i => -(mulHL _ ((isStep_deriv hβ).mult_shift (glLength (N.a p) / 2) (ℓ + m)) (u i) +
          mulHL _ ((isStep_deriv hβ).mult_shift (glLength (N.a p) / 2) (ℓ + m)) (shH (glLength (N.a p)) (glTwist (N.a p)) (v i))))
        (fun i => mulHL _ ((isStep_deriv hβ).mult_refl (glLength (N.a p) / 2) (ℓ + m)) (v i) +
          mulHL _ ((isStep_deriv hβ).mult_refl (glLength (N.a p) / 2) (ℓ + m)) (shH (-glLength (N.a p)) (-glTwist (N.a p)) (u i)))) i =
    mulHL _ ((isStep_deriv hβ).mult_shift (glLength (N.a p) / 2) (ℓ + m)) (u i) +
      mulHL _ ((isStep_deriv hβ).mult_shift (glLength (N.a p) / 2) (ℓ + m)) (shH (glLength (N.a p)) (glTwist (N.a p)) (v i)) := by
  rw [antiL_pr]
  exact cut_ident hβ _ _ _ _

include hp ha in
/-- The terms with `X`. -/
lemma antiL_X (m : ℕ) (c : κ → ℝ) (i : ι) : antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m
    ((N.platF hℓ δ h0 hmono (isStep_deriv hβ) p m c).1, -(N.platF hℓ δ h0 hmono (isStep_deriv hβ) p m c).2) i =
      -mulT (by omega) N.Xx p (fun j => c j • bump hβ (glLength (N.a p) / 2) (ℓ + m) (δ_nonneg δ h0 hmono m)) i := by
  set R := glLength (N.a p) with hR
  have hk : 2 ≤ ℓ + m := by omega
  have e0 : ((N.platF hℓ δ h0 hmono (isStep_deriv hβ) p m c).1, -(N.platF hℓ δ h0 hmono (isStep_deriv hβ) p m c).2) =
      pr (h0 := h0) (hmono := hmono) m (mulT hk N.Xx p fun j => c j • sP (isStep_deriv hβ) δ h0 hmono ℓ m R)
        (mulT hk N.Xy p fun j => c j • -sN (isStep_deriv hβ) δ h0 hmono ℓ m R) := by
    have e1 : (mulT hk N.Xy p fun j => c j • -sN (isStep_deriv hβ) δ h0 hmono ℓ m R) =
        -mulT hk N.Xy p fun j => c j • sN (isStep_deriv hβ) δ h0 hmono ℓ m R := by
      have := mulT_smul hk N.Xy p (-1) fun j => c j • sN (isStep_deriv hβ) δ h0 hmono ℓ m R
      rw [neg_one_smul, neg_one_smul] at this
      rw [← this]; exact congrArg _ (funext fun j => smul_neg _ _)
    rw [platF_eq_pr, e1]
    exact Prod.ext rfl (funext fun i => (map_neg (qNo ℓ δ h0 hmono m) _).symm)
  have e2 : mulHL _ (m5 hβ R (ℓ + m)) (sP (isStep_deriv hβ) δ h0 hmono ℓ m R) +
      mulHL _ (m1 hβ R (ℓ + m)) (shH R (glTwist (N.a p)) (-sN (isStep_deriv hβ) δ h0 hmono ℓ m R)) =
        -bump hβ (R / 2) (ℓ + m) (δ_nonneg δ h0 hmono m) := by
    rw [map_neg, map_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add, eq_comm, neg_add_eq_iff_eq_add]
    refine H_ext ?_
    filter_upwards [val_add_ae (bump hβ (R / 2) (ℓ + m) (δ_nonneg δ h0 hmono m))
        (mulHL _ (m5 hβ R (ℓ + m)) (sP (isStep_deriv hβ) δ h0 hmono ℓ m R)),
      val_m5_sP (h0 := h0) (hmono := hmono) (ℓ := ℓ) hβ (isStep_deriv hβ) (N.two_le_R hp ha) m,
      val_m1_sN (h0 := h0) (hmono := hmono) (ℓ := ℓ) hβ (isStep_deriv hβ) (N.two_le_R hp ha) (glTwist (N.a p)) m,
      Neck.val_toH (m := ℓ + m) (hδ := δ_nonneg δ h0 hmono m) (isTest_deriv hβ (R / 2))] with y a b c e
    rw [a, b, c, show H.val (bump hβ (R / 2) (ℓ + m) (δ_nonneg δ h0 hmono m)) y = _ from e, deriv_neg_cut hβ]
    ring
  rw [e0, antiL_pr_X N hℓ hβ hp ha, e2]
  have := mulT_smul hk N.Xx p (-1) fun j => c j • bump hβ (R / 2) (ℓ + m) (δ_nonneg δ h0 hmono m)
  rw [neg_one_smul, neg_one_smul] at this
  rw [← Pi.neg_apply, ← this]
  exact congrFun (congrArg _ (funext fun j => smul_neg _ _)) i

include hp ha in
/-- The main term: `⊖̂_a (D u, D v) = D(⊖̂_a (u, v)) - β'(s - R/2)(u + v)`. -/
lemma antiL_D (m : ℕ) (u v : Cyl (ℓ + 1) δ h0 hmono ι m) (i : ι) :
    DT hℓ m N.Jx N.Sx p (antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m (pr (h0 := h0) (hmono := hmono) m u v)) i =
      antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m (pr (h0 := h0) (hmono := hmono) m (DT hℓ m N.Jx N.Sx p u) (DT hℓ m N.Jy N.Sy p v)) i +
        (mulHL _ ((isStep_deriv hβ).mult_shift (glLength (N.a p) / 2) (ℓ + m)) (inC ℓ m _ (u i)) +
          mulHL _ ((isStep_deriv hβ).mult_shift (glLength (N.a p) / 2) (ℓ + m)) (shH (glLength (N.a p)) (glTwist (N.a p)) (inC ℓ m _ (v i)))) := by
  set R := glLength (N.a p)
  have d1 : deriv (fun s => βa β R s) = fun s => deriv β (s - R / 2) := funext fun s => deriv_comp_sub_const (f := β) (R / 2) s
  have d5 : deriv (fun s => βa β R s - 1) = fun s => deriv β (s - R / 2) := funext fun s => by
    rw [deriv_sub_const]; exact congrFun d1 s
  have h1 : Mult (ℓ + m) (deriv fun s => βa β R s) := d1 ▸ (isStep_deriv hβ).mult_shift (R / 2) (ℓ + m)
  have h5 : Mult (ℓ + m) (deriv fun s => βa β R s - 1) := d5 ▸ (isStep_deriv hβ).mult_shift (R / 2) (ℓ + m)
  have c1 : ∀ w : H (ℓ + m) (δ_nonneg δ h0 hmono m), mulHL _ h1 w = mulHL _ ((isStep_deriv hβ).mult_shift (R / 2) (ℓ + m)) w :=
    fun w => mulHL_congr d1 _ _ w
  have c5 : ∀ w : H (ℓ + m) (δ_nonneg δ h0 hmono m), mulHL _ h5 w = mulHL _ ((isStep_deriv hβ).mult_shift (R / 2) (ℓ + m)) w :=
    fun w => mulHL_congr d5 _ _ w
  have e0 : antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m (pr (h0 := h0) (hmono := hmono) m u v) =
      (fun i => mulHL _ (m5 hβ R (ℓ + 1 + m)) (u i)) + fun i => mulHL _ (m1 hβ R (ℓ + 1 + m)) (shH R (glTwist (N.a p)) (v i)) := rfl
  rw [e0, DT_add, DT_mulHL hℓ m N.Jx N.Sx p (m5 hβ R (ℓ + 1 + m)) (m5 hβ R (ℓ + m)) h5,
    DT_mulHL hℓ m N.Jx N.Sx p (m1 hβ R (ℓ + 1 + m)) (m1 hβ R (ℓ + m)) h1,
    DT_shH hℓ m N.Jx N.Sx p (N.match_J p hp ha) (N.match_S p hp ha), c1, c5, inC_shH, antiL_pr]
  abel

include hp ha in
/-- **The operator in the coordinates of the anti-gluing**: `⊖̂_a (D_p h + c_p h) = T_{R/2}(⊖̂_a h, λ(p, h))`. -/
theorem antiL_dcOp (m : ℕ) (x : (pairSc (ℓ + 1) δ h0 hmono ι) m) :
    antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m (N.dcOp hℓ δ h0 hmono hβ p m x) =
      N.cylOp hℓ δ h0 hmono hβ (glLength (N.a p) / 2) p m
        (antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m x, N.lam (ℓ := ℓ + 1) (by omega) δ h0 hmono p m x) := by
  obtain ⟨u, v, rfl⟩ := exists_pr m x
  set c := N.lam (ℓ := ℓ + 1) (by omega) δ h0 hmono p m (pr m u v) with hc
  have e1 : N.dcOp hℓ δ h0 hmono hβ p m (pr m u v) = N.dOp hℓ δ h0 hmono p m (pr m u v) +
      sgnOp δ h0 hmono m (ctOp ℓ δ h0 hmono (isStep_deriv hβ) (N.a p) m (inPair hℓ δ h0 hmono m (pr m u v)) +
        (-1 : ℝ) • N.kapOp (ℓ := ℓ + 1) (by omega) δ h0 hmono (isStep_deriv hβ) hℓ p m (pr m u v)) := rfl
  rw [e1, dOp_pr, inPair_pr, sgn_ct_pr hβ ha (N.small p hp.1), kapOp_eq, map_add, map_add]
  funext i
  rw [Pi.add_apply, Pi.add_apply, N.antiL_cut hβ hp ha, N.antiL_X hℓ hβ hp ha]
  change _ = DT hℓ m N.Jx N.Sx p _ i - mulT _ N.Xx p (fun j => (2 * c j) • bump hβ _ _ _) i
  rw [N.antiL_D hℓ hβ hp ha, ← add_assoc, sub_eq_add_neg]
  rfl

include hp ha in
/-- **The filler in the coordinates of the anti-gluing**: `G_p h = wedL (T_{R/2}(⊖̂_a h, λ(p, h)))`. -/
theorem fillOp_eq (m : ℕ) (x : (pairSc (ℓ + 1) δ h0 hmono ι) m) : N.fillOp hℓ δ h0 hmono hβ p m x =
    wedL hβ m (glLength (N.a p)) (glTwist (N.a p)) (N.cylOp hℓ δ h0 hmono hβ (glLength (N.a p) / 2) p m
      (antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m x, N.lam (ℓ := ℓ + 1) (by omega) δ h0 hmono p m x)) := by
  change N.dcOp hℓ δ h0 hmono hβ p m x + (-1 : ℝ) • rhoOp ℓ δ h0 hmono hβ (N.a p) m (N.dcOp hℓ δ h0 hmono hβ p m x) = _
  rw [rhoOp_eq hβ m ha (N.lt_half hp), N.antiL_dcOp hℓ hβ hp ha, neg_one_smul, ← sub_eq_add_neg, sub_sub_cancel]

end Fixed

/-! ## 4. The three properties -/

variable {p : P} (hp : p ∈ N.D ∩ N.C)
include hp

/-- **`G_p ∘ π_p = 0`**: the filler vanishes on the retract. -/
theorem fillOp_projOp (m : ℕ) (x : (pairSc (ℓ + 1) δ h0 hmono ι) m) :
    N.fillOp hℓ δ h0 hmono hβ p m (N.projOp (ℓ := ℓ + 1) (by omega) δ h0 hmono hβ p m x) = 0 := by
  by_cases ha : N.a p = 0
  · exact N.fillOp_of_zero hℓ hβ ha m _
  · rw [N.fillOp_eq hℓ hβ hp ha, N.antiL_projOp (ℓ := ℓ + 1) (by omega) hβ hp ha, N.lam_projOp (ℓ := ℓ + 1) (by omega) hβ hp ha]
    exact (congrArg _ (N.cylOp_zero hℓ hβ _ p m)).trans (map_zero _)

/-- **`π̂_a ∘ G_p = 0`**: the filler has values in the complement. -/
theorem rhoOp_fillOp (m : ℕ) (x : (pairSc (ℓ + 1) δ h0 hmono ι) m) :
    rhoOp ℓ δ h0 hmono hβ (N.a p) m (N.fillOp hℓ δ h0 hmono hβ p m x) = 0 := by
  by_cases ha : N.a p = 0
  · rw [N.fillOp_of_zero hℓ hβ ha, map_zero]
  · rw [N.fillOp_eq hℓ hβ hp ha, rhoOp_eq hβ m ha (N.lt_half hp), antiL_wedL, sub_self]

/-- **`G_p h = 0` implies `π_p h = h`**, under (F). -/
theorem projOp_eq_self_of_fillOp (hF : N.a p ≠ 0 → N.IsoAt hℓ δ h0 hmono hβ p) (m : ℕ) (x : (pairSc (ℓ + 1) δ h0 hmono ι) m)
    (hx : N.fillOp hℓ δ h0 hmono hβ p m x = 0) : N.projOp (ℓ := ℓ + 1) (by omega) δ h0 hmono hβ p m x = x := by
  by_cases ha : N.a p = 0
  · exact N.projOp_of_zero _ hβ ha m x
  · rw [N.fillOp_eq hℓ hβ hp ha] at hx
    have h1 := congrArg (antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m) hx
    rw [antiL_wedL, map_zero, ← N.cylOp_zero hℓ hβ (glLength (N.a p) / 2) p m] at h1
    have h2 := ((hF ha).shift N hℓ hβ (glLength (N.a p) / 2) m).1 h1
    exact (N.projOp_eq_self_iff _ hβ hp ha m x).2 ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-- `G_p` maps onto `ker π̂_a`, under (F). -/
theorem exists_fillOp_eq (hF : N.a p ≠ 0 → N.IsoAt hℓ δ h0 hmono hβ p) (m : ℕ) (ξ : (pairSc ℓ δ h0 hmono ι) m)
    (hξ : rhoOp ℓ δ h0 hmono hβ (N.a p) m ξ = 0) : ∃ x, N.projOp (ℓ := ℓ + 1) (by omega) δ h0 hmono hβ p m x = 0 ∧
      N.fillOp hℓ δ h0 hmono hβ p m x = ξ := by
  have hl : 2 ≤ ℓ + 1 := by omega
  have h : ∃ x, N.fillOp hℓ δ h0 hmono hβ p m x = ξ := by
    by_cases ha : N.a p = 0
    · rw [ha, rhoOp_zero] at hξ
      exact ⟨0, by rw [map_zero, hξ]⟩
    · obtain ⟨y, hy⟩ := ((hF ha).shift N hℓ hβ (glLength (N.a p) / 2) m).2 (antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m ξ)
      refine ⟨N.ofAnti hl hβ p m y, ?_⟩
      rw [N.fillOp_eq hℓ hβ hp ha, N.antiL_ofAnti hl hβ hp ha, N.lam_ofAnti hl hβ hp ha]
      refine (congrArg _ hy).trans ?_
      rw [rhoOp_eq hβ m ha (N.lt_half hp)] at hξ
      exact (sub_eq_zero.1 hξ).symm
  obtain ⟨x, hx⟩ := h
  refine ⟨x - N.projOp hl δ h0 hmono hβ p m x, ?_, ?_⟩
  · rw [map_sub, N.projOp_idem hl hβ hp, sub_self]
  · rw [map_sub, N.fillOp_projOp hℓ hβ hp, sub_zero, hx]

/-- **The linearization of the complementary part**: under (F), `G_p` is a linear isomorphism of `ker π_p ⊂ E_m` onto
`ker π̂_a ⊂ F_m`, on every level `m`, `a(p) = 0` included. -/
def fillEquiv (hF : N.a p ≠ 0 → N.IsoAt hℓ δ h0 hmono hβ p) (m : ℕ) :
    LinearMap.ker (N.projOp (ℓ := ℓ + 1) (by omega) δ h0 hmono hβ p m).toLinearMap ≃ₗ[ℝ]
      LinearMap.ker (rhoOp (ι := ι) ℓ δ h0 hmono hβ (N.a p) m).toLinearMap :=
  LinearEquiv.ofBijective (((N.fillOp hℓ δ h0 hmono hβ p m).toLinearMap.comp (Submodule.subtype _)).codRestrict _
    fun x => N.rhoOp_fillOp hℓ hβ hp m _) (by
      constructor
      · refine (injective_iff_map_eq_zero _).2 fun x hx => Subtype.ext ?_
        have h1 : N.fillOp hℓ δ h0 hmono hβ p m x.1 = 0 := congrArg Subtype.val hx
        have h2 : N.projOp (ℓ := ℓ + 1) (by omega) δ h0 hmono hβ p m x.1 = 0 := x.2
        exact (N.projOp_eq_self_of_fillOp hℓ hβ hp hF m x.1 h1).symm.trans h2
      · rintro ⟨ξ, hξ⟩
        obtain ⟨x, h1, h2⟩ := N.exists_fillOp_eq hℓ hβ hp hF m ξ hξ
        exact ⟨⟨x, h1⟩, Subtype.ext h2⟩)

lemma fillEquiv_apply (hF : N.a p ≠ 0 → N.IsoAt hℓ δ h0 hmono hβ p) (m : ℕ)
    (x : LinearMap.ker (N.projOp (ℓ := ℓ + 1) (by omega) δ h0 hmono hβ p m).toLinearMap) :
    ((N.fillEquiv hℓ hβ hp hF m x : _) : (pairSc ℓ δ h0 hmono ι) m) = N.fillOp hℓ δ h0 hmono hβ p m x.1 := rfl

end NeckData

end SFT.Filler
