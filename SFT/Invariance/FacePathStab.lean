import SFT.Invariance.FacePathSplit

/-!
# Columns and conditions of a building along a path, from those of the floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14 and 18; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

The columns are forms over the parts, extended by `0` and projected onto the fibre; the conditions are those on the parts together with `-r`.

* **`FaceSetup.isSplitStab_path`**: at each point `γ(q)` of the path the stabilization of the building is the one of `(c_u, c_v)`, `(π_u, π_v, -r)` in the sense of `IsSplitStab`.
* `FaceSetup.exists_extQ`: forms with given restrictions to the parts and values `0` over the cylinders.
* **`FaceSetup.onto_and_constQ`**: if the three stabilizations are good at `γ(q)`, the variations of the parts are independent there, and a variation which is constant on the parts and on the cylinders is `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler RetractBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {ι : Type} [Fintype ι]

namespace FaceSetup

variable {x : a.S.A.X.PObj.Level 1} {𝒥 : Type} [Fintype 𝒥] {F : FaceSetup a x 𝒥} {U : Set (F.X.Var 0)} (G : F.GermDom U) (γ : F.X.OpenPath U) (Λ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))

variable [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × a.S.A.Obj)] [∀ n : ℕ, ParacompactSpace (pullbackSpace a.S.A.P (Prod.snd : (Fin n → ℝ) × a.S.A.Obj → a.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace ((Fin k → ℝ) × ((Fin n → ℝ) × a.S.A.Obj))]
  [∀ k n : ℕ, ParacompactSpace (pullbackSpace (pullbackProj a.S.A.P (Prod.snd : (Fin n → ℝ) × a.S.A.Obj → a.S.A.Obj)) (Prod.snd : (Fin k → ℝ) × ((Fin n → ℝ) × a.S.A.Obj) → (Fin n → ℝ) × a.S.A.Obj))]

variable [∀ β : Building H 3 (δ.δ 0).δ, β.Partition]
  {G γ Λ} (s : PathSections G γ Λ) (hP : F.HasParts) (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hf : a.S.A.B.IsScFredholmSection a.F) (hΛ : F.CylInj Λ) (hV : F.VanishCond Λ) (h0 : F.CylHol)


/-! ## 1. The columns and the conditions -/

variable (q : Icc (0 : Fin 1 → ℝ) 1) (D : PathD G γ Λ hf) {bu bv : 𝒥} {mu mv : ℕ} {Ku Kv : Type} [NormedAddCommGroup Ku] [NormedSpace ℝ Ku] [FiniteDimensional ℝ Ku] [NormedAddCommGroup Kv] [NormedSpace ℝ Kv] [FiniteDimensional ℝ Kv]

/-- The stabilization at `γ(q)`: the columns `j` of `D`, and the conditions `(π_u, π_v, -r)`. -/
def stabQ (j : Fin (mu + mv) → Fin D.k) (πu : (F.Xb bu).Sp 0 →L[ℝ] Ku) (πv : (F.Xb bv).Sp 0 →L[ℝ] Kv) : Stab ↥(cpt G γ Λ q).T ↥(cpt G γ Λ q).K ((Fin mu → ℝ) × (Fin mv → ℝ)) ((Ku × Kv) × ℝ) :=
  (D.stabSub (hysQ G γ Λ) j (condAt G γ bu bv πu πv q) q).mapC (appendE mu mv)

/-- The stabilization at the part. -/
def stabbQ {b : 𝒥} {m : ℕ} (Db : PathDb G γ Λ hf b) (j : Fin m → Fin Db.k) {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (π : (F.Xb b).Sp 0 →L[ℝ] K) : Stab ↥(cptb G γ Λ q b).T ↥(cptb G γ Λ q b).K (Fin m → ℝ) K :=
  Db.stabSub (fun q => hybQ G γ Λ q b) j π q

/-- The columns `j` of the data at the part are the projections of the forms `e_i`, at the parameter `q`. -/
def ColsAt {b : 𝒥} {m : ℕ} (Db : PathDb G γ Λ hf b) (j : Fin m → Fin Db.k) (e : Fin m → (F.Xb b).Fm 0) (q : Fin 1 → ℝ) : Prop :=
  ∀ i, (F.Tb b).chart.principal (Polyfold.pullbackSlice (Db.s (j i)) q) ((F.Tb b).chart.φ (pathPtb G γ Λ b q)) = (F.Tb b).proj (F.isCxProj_b b) (F.gb b (γ.u (q 0))) (e i)

/-- The columns `j` of the data at the building are the projections of the forms `e_i`, extended by `0`. -/
def ExtColsAt {b : 𝒥} {m : ℕ} (j : Fin m → Fin D.k) (e : Fin m → (F.Xb b).Fm 0) (q : Fin 1 → ℝ) : Prop :=
  ∀ i, F.T.chart.principal (Polyfold.pullbackSlice (D.s (j i)) q) (F.T.chart.φ (pathPt G γ Λ q)) = F.T.proj F.isCxProj (F.X.var (γ.u (q 0))) (F.extb b 0 (e i))

theorem coe_col (j : Fin (mu + mv) → Fin D.k) (πu : (F.Xb bu).Sp 0 →L[ℝ] Ku) (πv : (F.Xb bv).Sp 0 →L[ℝ] Kv) {eu : Fin mu → (F.Xb bu).Fm 0} {ev : Fin mv → (F.Xb bv).Fm 0} (hu : ExtColsAt hf D (j ∘ Fin.castAdd mv) eu q) (hv : ExtColsAt hf D (j ∘ Fin.natAdd mu) ev q)
    (y : (Fin mu → ℝ) × (Fin mv → ℝ)) : (((stabQ hf q D j πu πv).c y).1 : F.X.Fm 0) = F.T.proj F.isCxProj (F.X.var (γ.u ((q : Fin 1 → ℝ) 0))) (F.extb bu 0 (∑ i, y.1 i • eu i) + F.extb bv 0 (∑ i, y.2 i • ev i)) :=
  (D.coe_phiSub (hysQ G γ Λ) j q (appendE mu mv y)).trans (sum_appendE (a := mu) (b := mv) (V := F.X.Fm 0) (W := F.X.Fm 0) (c := fun l => show F.X.Fm 0 from F.T.chart.principal (Polyfold.pullbackSlice (D.s (j l)) q) (F.T.chart.φ (pathPt G γ Λ q))) (e₁ := eu) (e₂ := ev) (F.T.proj F.isCxProj (F.X.var (γ.u ((q : Fin 1 → ℝ) 0))) : F.X.Fm 0 →ₗ[ℝ] F.X.Fm 0) (F.extb bu 0 : (F.Xb bu).Fm 0 →ₗ[ℝ] F.X.Fm 0) (F.extb bv 0 : (F.Xb bv).Fm 0 →ₗ[ℝ] F.X.Fm 0) hu hv y)

theorem coe_colb {b : 𝒥} {m : ℕ} (Db : PathDb G γ Λ hf b) (j : Fin m → Fin Db.k) {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] (π : (F.Xb b).Sp 0 →L[ℝ] K) {e : Fin m → (F.Xb b).Fm 0} (h : ColsAt hf Db j e q) (y : Fin m → ℝ) :
    (((stabbQ hf q Db j π).c y).1 : (F.Xb b).Fm 0) = (F.Tb b).proj (F.isCxProj_b b) (F.gb b (γ.u ((q : Fin 1 → ℝ) 0))) (∑ i, y i • e i) :=
  (Db.coe_phiSub (fun q => hybQ G γ Λ q b) j q y).trans (sum_cols (V := (F.Xb b).Fm 0) (W := (F.Xb b).Fm 0) ((F.Tb b).proj (F.isCxProj_b b) (F.gb b (γ.u ((q : Fin 1 → ℝ) 0))) : (F.Xb b).Fm 0 →ₗ[ℝ] (F.Xb b).Fm 0) h y)

variable (G γ)

/-- **The stabilization of the building is the one of the parts**, at each point of the path. -/
theorem isSplitStab_path (hV : F.VanishCond Λ) (hne : bu ≠ bv) {Du : PathDb G γ Λ hf bu} {Dv : PathDb G γ Λ hf bv} (j : Fin (mu + mv) → Fin D.k) {ju : Fin mu → Fin Du.k} {jv : Fin mv → Fin Dv.k} (πu : (F.Xb bu).Sp 0 →L[ℝ] Ku) (πv : (F.Xb bv).Sp 0 →L[ℝ] Kv)
    {eu : Fin mu → (F.Xb bu).Fm 0} {ev : Fin mv → (F.Xb bv).Fm 0} (hu : ExtColsAt hf D (j ∘ Fin.castAdd mv) eu q) (hv : ExtColsAt hf D (j ∘ Fin.natAdd mu) ev q) (hu' : ColsAt hf Du ju eu q) (hv' : ColsAt hf Dv jv ev q) :
    IsSplitStab (dgQ G γ hP ha hf hΛ q) (ContinuousLinearMap.pi fun b => dgbQ G γ hP ha hf hΛ q b) (ContinuousLinearMap.pi fun b => resQ G γ hP ha hf hΛ q b) (ContinuousLinearMap.pi fun z => valQ G γ hP ha hf hΛ q z) (outQ G γ Λ q) bu bv
      (stabQ hf q D j πu πv) (stabbQ hf q Du ju πu) (stabbQ hf q Dv jv πv) where
  col_u y := Subtype.ext (by
    refine (congrArg (F.resb bu 0) (coe_col hf q D j πu πv hu hv y)).trans ((resb_proj G bu (γ.u_mem _) _).trans ?_)
    refine Eq.trans (congrArg _ ?_) (coe_colb hf q Du ju πu hu' y.1).symm
    rw [map_add, resb_extb, resb_extb_of_ne hne, add_zero])
  col_v y := Subtype.ext (by
    refine (congrArg (F.resb bv 0) (coe_col hf q D j πu πv hu hv y)).trans ((resb_proj G bv (γ.u_mem _) _).trans ?_)
    refine Eq.trans (congrArg _ ?_) (coe_colb hf q Dv jv πv hv' y.2).symm
    rw [map_add, resb_extb, resb_extb_of_ne hne.symm, zero_add])
  col_z y := funext fun z => (congrArg (Λ z) (coe_col hf q D j πu πv hu hv y)).trans (val_proj G hV (γ.u_mem _) (fun y' _ hy' => (map_add (evF 0 y') _ _).trans ((congrArg₂ (· + ·) (evF_extb bu _ hy') (evF_extb bv _ hy')).trans (add_zero _))) z)
  cond w := Prod.ext (congrArg πu (coe_dgbQ hP ha hf hΛ q bu w).symm) (congrArg πv (coe_dgbQ hP ha hf hΛ q bv w).symm)
  out t := rfl

/-! ## 2. The hypotheses of the linear algebra -/

/-- **Forms with given restrictions to the parts and the values `0` over the cylinders.** -/
theorem exists_extQ (hV : F.VanishCond Λ) (q : Fin 1 → ℝ) (κ : ∀ b, ↥(cptb G γ Λ q b).K) : ∃ k, (ContinuousLinearMap.pi fun b => resQ G γ hP ha hf hΛ q b) k = κ ∧ (ContinuousLinearMap.pi fun z => valQ G γ hP ha hf hΛ q z) k = 0 := by
  classical
  have hp := chart_pathPt G γ Λ q
  let ζ : F.X.Fm 0 := ∑ b, F.extb b 0 (κ b).1
  have h1 : ∀ b, F.resb b 0 ζ = (κ b).1 := fun b => (map_sum (F.resb b 0) _ _).trans ((Finset.sum_eq_single b (fun b' _ h => resb_extb_of_ne h.symm _) fun h => absurd (Finset.mem_univ b) h).trans (resb_extb b _))
  have h2 : ∀ y, F.B.IsTrivialCyl y → evF 0 y ζ = 0 := fun y hy => (map_sum (evF 0 y) _ _).trans (Finset.sum_eq_zero fun b _ => evF_extb b _ hy)
  have h3 := F.T.proj_mem F.isCxProj (pathPt_mem G γ Λ q) (pathPt_mem_smooth G Λ γ q) ζ
  have h4 : (F.T.pt (pathPt G γ Λ q)).1 = F.X.var (γ.u (q 0)) := pt_pt G Λ (γ.u_mem _)
  rw [h4] at h3
  refine ⟨⟨F.T.proj F.isCxProj (F.X.var (γ.u (q 0))) ζ, h3⟩, funext fun b => Subtype.ext ?_, funext fun z => ?_⟩
  · refine (resb_proj G b (γ.u_mem _) ζ).trans ((congrArg _ (h1 b)).trans ?_)
    have h5 := (F.Tb b).proj_eq_self (F.isCxProj_b b) (pathPtb_mem G γ Λ b q) (pathPtb_mem_smooth G Λ γ b q) (κ b).2
    have h6 : ((F.Tb b).pt (pathPtb G γ Λ b q)).1 = F.gb b (γ.u (q 0)) := ptb_ptb G Λ b (γ.u_mem _)
    rw [h6] at h5
    exact h5
  · exact val_proj G hV (γ.u_mem _) (fun y _ hy => h2 y hy) z

section Irred

attribute [local irreducible] ChartTriv.chart

/-- **The restrictions to the parts and the values over the cylinders** are together injective. -/
theorem injQ (q : Fin 1 → ℝ) (k : ↥(cpt G γ Λ q).K) (h1 : (ContinuousLinearMap.pi fun b => resQ G γ hP ha hf hΛ q b) k = 0) (h2 : (ContinuousLinearMap.pi fun z => valQ G γ hP ha hf hΛ q z) k = 0) : k = 0 :=
  (germQ G γ hP ha hf hΛ q).res_val_injective (hysQ G γ Λ q) (hybQ G γ Λ q) k h1 h2

/-- The derivative of the values on the trivial cylinders. -/
def dYQ (q : Fin 1 → ℝ) : F.X.Var 0 →ₗ[ℝ] ∀ _ : CylPt (F.T.bld (a.S.A.X.PObj.levelVal 1 x)), (valSp ι) 0 := LinearMap.pi fun z => ContinuousLinearMap.toLinearMap (show F.X.Var 0 →L[ℝ] (valSp ι) 0 from (germQ G γ hP ha hf hΛ q).dY a.F z)

theorem dYQ_apply (q : Fin 1 → ℝ) (w : F.X.Var 0) (z) : dYQ G γ hP ha hf hΛ q w z = (germQ G γ hP ha hf hΛ q).dY a.F z w := rfl

end Irred

/-- **`-r` is zero exactly on the range of `Dg`.** -/
theorem outQ_eq_zero_iff (h1 : F.B.top = 1) (q : Fin 1 → ℝ) (t : ↥(cpt G γ Λ q).T) : outQ G γ Λ q t = 0 ↔ ∃ w, dgQ G γ hP ha hf hΛ q w = t := by
  have h2 := outL_eq_zero_iff_deriv G Λ (γ.u_mem (q 0)) (γ.u_smooth F.smooth_v₀ _) (γ.center_add_mem (q 0)) (x' := ptL G γ Λ q) rfl h1 (exists_chartVec_eq (A := a.S.A) (x := ptL G γ Λ q) (cpt G γ Λ q) rfl t)
  refine h2.trans (exists_congr fun w => ?_)
  rw [Subtype.ext_iff, coe_dgQ_raw]
  exact Iff.rfl

variable (s : PathSections G γ Λ) (hV : F.VanishCond Λ) (h0 : F.CylHol) (h1 : F.B.top = 1) (hne : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv) {Db : ∀ b, PathDb G γ Λ hf b} (hD : D.S = s.S) (hDb : ∀ b, (Db b).S = s.Sb b)
  {j : Fin (mu + mv) → Fin D.k} {ju : Fin mu → Fin (Db bu).k} {jv : Fin mv → Fin (Db bv).k} {πu : (F.Xb bu).Sp 0 →L[ℝ] Ku} {πv : (F.Xb bv).Sp 0 →L[ℝ] Kv}
  {eu : Fin mu → (F.Xb bu).Fm 0} {ev : Fin mv → (F.Xb bv).Fm 0} (hu : ExtColsAt hf D (j ∘ Fin.castAdd mv) eu q) (hv : ExtColsAt hf D (j ∘ Fin.natAdd mu) ev q) (hu' : ColsAt hf (Db bu) ju eu q) (hv' : ColsAt hf (Db bv) jv ev q)
  (gu : (stabbQ hf q (Db bu) ju πu).Good ((Db bu).op (fun q => hybQ G γ Λ q bu) q)) (gv : (stabbQ hf q (Db bv) jv πv).Good ((Db bv).op (fun q => hybQ G γ Λ q bv) q))

include s hV h0 h1 hne hall hD hDb hu hv hu' hv' gu gv in
/-- **The conditions of `BlockData` at `γ(q)`** from the stabilizations. -/
theorem onto_and_constQ (g : (stabQ hf q D j πu πv).Good (D.op (hysQ G γ Λ) q)) :
    (∀ τ k, ∃ w, (ContinuousLinearMap.pi fun b => dgbQ G γ hP ha hf hΛ q b) w = τ ∧ dYQ G γ hP ha hf hΛ q w = (ContinuousLinearMap.pi fun z => valQ G γ hP ha hf hΛ q z) k) ∧
      ∀ w, (ContinuousLinearMap.pi fun b => dgbQ G γ hP ha hf hΛ q b) w = 0 → dYQ G γ hP ha hf hΛ q w = 0 → dgQ G γ hP ha hf hΛ q w = 0 :=
  (isSplitStab_path G γ hP ha hf hΛ q D hV hne j πu πv hu hv hu' hv').onto_and_const hne hall (fun w => res_opQ G γ s hP ha hf hΛ D hD hDb q w bu) (fun w => res_opQ G γ s hP ha hf hΛ D hD hDb q w bv) (fun w => funext fun z => val_opQ G γ s hP ha hf hΛ D hV h0 hD q w z)
    (outQ_eq_zero_iff G γ hP ha hf hΛ h1 q) (injQ G γ hP ha hf hΛ q) g gu gv (exists_extQ G γ hP ha hf hΛ hV q)

end FaceSetup

end SFT
