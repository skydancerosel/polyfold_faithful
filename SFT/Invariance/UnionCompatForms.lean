import SFT.Invariance.UnionPartForms

/-!
# The linearizations of the forms which agree on the common part

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.3–18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Definition 6.2.1.

A building with one floor is covered by two parts `0`, `1` with the intersection `2`. Given are elements `S_k` of `Lin(∂̄_J̃, x_k)` at the parts whose values along the variations are the restrictions of one map.

* `UnionSetup.sub_formb`, `UnionSetup.scDeriv_sub_formb`: the change of the forms on the common part has derivative `0` along the variations.
* `UnionSetup.Forms`: sc-smooth functions near the centres of the charts, with values in the forms of level `1` over the building and over the parts, which are compatible with the restrictions.
* **`UnionSetup.exists_forms`**: there are such forms for which the derivative of `∂̄_J̃ - e_k` along the variations is `S_k`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold StrongRetr

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.X.PObj.Level 1}

/-- **An sc-operator after a map at a point of an open set**: the derivative. -/
theorem scDeriv_op_comp' {V F F' : ScBanach} {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) (S : ScOperator F F') {d : V 0 → F 0} (hd : IsScSmooth U d) :
    IsScSmooth (E := V) (F := F') U (fun u => S 0 (d u)) ∧ ∀ v, scDeriv (E := V) (F := F') U (fun u => S 0 (d u)) 0 v = S 0 (scDeriv U d 0 v) := by
  have hUd := (relOpen_univ hU).isScDomain
  have h1U : (0 : V 1) ∈ V.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  refine ⟨IsScSmooth.comp (f := d) (g := S 0) hUd (isScDomain_univ _) (S.isScSmooth (isScDomain_univ _)) hd (mapsTo_univ _ _), fun v => ?_⟩
  have h2 := scDeriv_comp_apply' (G := F') (g := S 0) (relOpen_univ hU) (relOpen_univ isOpen_univ) hd.isSc1 (S.isScSmooth (isScDomain_univ _)).isSc1 (mapsTo_univ _ _) h1U v
  rw [S.scDeriv_eq (isScDomain_univ _) (mem_univ _)] at h2
  exact h2.symm

/-- The derivative of a combination of two maps, where the change does not contribute to first order. -/
theorem scDeriv_change {V F F₁ F₂ : ScBanach} {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) (r₁ : ScOperator F F₁) (x₁ : ScOperator F₁ F) (r₂ : ScOperator F F₂) (x₂ : ScOperator F₂ F) {d₁ : V 0 → F₁ 0} {d₂ : V 0 → F₂ 0}
    (h₁ : IsScSmooth U d₁) (h₂ : IsScSmooth U d₂) (h : ∀ v, scDeriv U d₂ 0 v = r₂ 0 (x₁ 0 (scDeriv U d₁ 0 v))) :
    IsScSmooth (E := V) (F := F₁) U (fun u => d₁ u + r₁ 0 (x₂ 0 (d₂ u - r₂ 0 (x₁ 0 (d₁ u))))) ∧ ∀ v, scDeriv (E := V) (F := F₁) U (fun u => d₁ u + r₁ 0 (x₂ 0 (d₂ u - r₂ 0 (x₁ 0 (d₁ u))))) 0 v = scDeriv U d₁ 0 v := by
  have hUd := (relOpen_univ hU).isScDomain
  have h1U : (0 : V 1) ∈ V.lvlSet U 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  obtain ⟨a1, a2⟩ := scDeriv_op_comp' hU h0 x₁ h₁
  obtain ⟨b1, b2⟩ := scDeriv_op_comp' hU h0 (F₂.negOp.comp r₂) a1
  have c1 := IsScSmooth.add hUd h₂ b1
  have c2 : ∀ v, scDeriv U (fun u => d₂ u + (F₂.negOp.comp r₂) 0 (x₁ 0 (d₁ u))) 0 v = 0 := fun v => by
    rw [scDeriv_add hUd h₂.isSc1 b1.isSc1 c1.isSc1 h1U, add_apply, b2, a2, h]
    exact add_neg_cancel _
  obtain ⟨d1, d2⟩ := scDeriv_op_comp' hU h0 x₂ c1
  obtain ⟨e1, e2⟩ := scDeriv_op_comp' hU h0 r₁ d1
  have g1 := IsScSmooth.add hUd h₁ e1
  have hq : ∀ u ∈ U, d₁ u + r₁ 0 (x₂ 0 (d₂ u + (F₂.negOp.comp r₂) 0 (x₁ 0 (d₁ u)))) = d₁ u + r₁ 0 (x₂ 0 (d₂ u - r₂ 0 (x₁ 0 (d₁ u)))) := fun u _ => congrArg (fun w => d₁ u + r₁ 0 (x₂ 0 w)) (sub_eq_add_neg _ _).symm
  refine ⟨g1.congr hUd hq, fun v => ?_⟩
  refine (scDeriv_congr hUd g1.isSc1 hq h1U v).symm.trans ?_
  rw [scDeriv_add hUd h₁.isSc1 e1.isSc1 g1.isSc1 h1U, add_apply, e2, d2, c2, map_zero, map_zero, add_zero]

namespace UnionSetup

variable (F : UnionSetup a x (Fin 3)) {σ : ∀ k, (F.𝔮 k).D'.𝓕.DefPar →L[ℝ] F.D.𝓕.DefPar} (Nf : ∀ k, (F.Xb k).Sp 0 → (F.Xb k).Fm 1)

/-- The section over the parts, read in the chart. -/
def secb (k : Fin 3) (y : (F.Xb k).Sp 0) : (F.Xb k).Fm 0 := (F.Tb k).chart.principal a.F y

/-- The section over the building, read in the chart. -/
def sec (p : F.X.Sp 0) : F.X.Fm 0 := F.T.chart.principal a.F p

/-- The chart point at the part `k`. -/
abbrev cptb (hyb : ∀ k, a.S.A.X.PObj.levelVal 1 (F.xb k) ∈ a.S.A.X.PObj.smoothSet) (k : Fin 3) : ChartPoint a.S.A.B (a.S.A.X.PObj.levelVal 1 (F.xb k)) :=
  chartPtOf (F.Tb k).chart (F.Tb k).isChart_chart ((F.Tb k).chart_source.symm.subset (F.tb k).mem) (hyb k)

theorem toBase_op {E F : ScBanach} (S : ScOperator E F) (η : E 1) : F.toBase 1 (S 1 η) = S 0 (E.toBase 1 η) := S.toBase_comm 1 η

variable {F} (hσ : ∀ k w, (F.𝔮 k).lam (σ k w) = w) (h2 : range (F.e 2) = range (F.e 0) ∩ range (F.e 1)) {U : Set (F.X.Var 0)} (G : F.GermDom U)

include G in
theorem resb_sec (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (k : Fin 3) {u : F.X.Var 0} (hu : u ∈ U) : F.resb k 0 (F.sec (F.X.var u)) = F.secb k (F.gb k u) := by
  have h1 := germ_n_f G ha hF k hu
  dsimp only [germ] at h1
  unfold sec secb
  exact h1

/-- The difference `f - N_k` along the germ. -/
def dif (k : Fin 3) (u : F.X.Var 0) : (F.Xb k).Fm 0 := F.secb k (F.gb k u) - (F.Xb k).Fm.toBase 1 (Nf k (F.gb k u))

include hσ h2 G in
/-- **`f - formb k` along the germ**: the change on the common part is a combination of the maps `f - N`. -/
theorem sub_formb (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) (k : Fin 3) {u : F.X.Var 0} (hu : u ∈ U) (hs : F.sig σ k (F.gb k u) ∈ U) :
    F.secb k (F.gb k u) - (F.Xb k).Fm.toBase 1 (F.formb σ Nf k (F.gb k u)) = dif Nf k u + F.resb k 0 (F.extb 2 0 (dif Nf 2 u - F.resb 2 0 (F.extb k 0 (dif Nf k u)))) := by
  have h4 : (F.Xb 2).Fm.toBase 1 (F.brk σ Nf k (F.gb k u)) = -(dif Nf 2 u - F.resb 2 0 (F.extb k 0 (dif Nf k u))) := by
    rw [brk, gb_sig hσ h2 G k hu hs, map_sub, toBase_op, toBase_op, dif, dif, map_sub, map_sub, ← resb_sec G ha hF k hu, resb_extb_resb h2, resb_sec G ha hF 2 hu]
    abel
  rw [formb, map_add, toBase_op, toBase_op, h4, map_neg, map_neg, sub_add_eq_sub_sub, sub_neg_eq_add]
  rfl

include hσ h2 G in
/-- **The derivative of `f - formb k` along the germ** is that of `f - N_k`, if these derivatives are the restrictions of one map. -/
theorem scDeriv_sub_formb (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : IsSection a.S.A.P a.F) {U' : Set (F.X.Var 0)} (hU' : IsOpen U') (h0 : (0 : F.X.Var 0) ∈ U') (hsub : U' ⊆ U) (hs : ∀ u ∈ U', ∀ k, F.sig σ k (F.gb k u) ∈ U)
    (hd : ∀ k, IsScSmooth (E := F.X.Var) (F := (F.Xb k).Fm) U (dif Nf k)) (S₀ : F.X.Var 0 → F.X.Fm 0) (hS : ∀ k v, scDeriv (E := F.X.Var) (F := (F.Xb k).Fm) U (dif Nf k) 0 v = F.resb k 0 (S₀ v)) (k : Fin 3) :
    IsScSmooth (E := F.X.Var) (F := (F.Xb k).Fm) U' (fun u => F.secb k (F.gb k u) - (F.Xb k).Fm.toBase 1 (F.formb σ Nf k (F.gb k u))) ∧
      ∀ v, scDeriv (E := F.X.Var) (F := (F.Xb k).Fm) U' (fun u => F.secb k (F.gb k u) - (F.Xb k).Fm.toBase 1 (F.formb σ Nf k (F.gb k u))) 0 v = F.resb k 0 (S₀ v) := by
  have hUd := (relOpen_univ hU').isScDomain
  have h1U : (0 : F.X.Var 1) ∈ F.X.Var.lvlSet U' 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have hd' : ∀ k, IsScSmooth (E := F.X.Var) (F := (F.Xb k).Fm) U' (dif Nf k) := fun k => (hd k).of_subset hUd hsub
  have hS' : ∀ k v, scDeriv (E := F.X.Var) (F := (F.Xb k).Fm) U' (dif Nf k) 0 v = F.resb k 0 (S₀ v) := fun k v => by rw [scDeriv_shrink hU' hsub h0 (hd k).isSc1, hS]
  obtain ⟨h3, h4⟩ := scDeriv_change hU' h0 (F.resb k) (F.extb k) (F.resb 2) (F.extb 2) (hd' k) (hd' 2) fun v => by rw [hS', hS', resb_extb_resb h2]
  have h5 : ∀ u ∈ U', dif Nf k u + F.resb k 0 (F.extb 2 0 (dif Nf 2 u - F.resb 2 0 (F.extb k 0 (dif Nf k u)))) = F.secb k (F.gb k u) - (F.Xb k).Fm.toBase 1 (F.formb σ Nf k (F.gb k u)) := fun u hu => (sub_formb Nf hσ h2 G ha hF k (hsub hu) (hs u hu k)).symm
  refine ⟨h3.congr hUd h5, fun v => ?_⟩
  exact (scDeriv_congr hUd h3.isSc1 h5 h1U v).symm.trans ((h4 v).trans (hS' k v))

/-! ## The forms -/

variable (F) in
/-- **Forms of level `1` over the building and over the parts, with the compatibility along the variations** `u ∈ U`: `r_k(e(p)) = e_k(p_k)`. They are defined near the centres. -/
structure Forms (U : Set (F.X.Var 0)) where
  W : Set (F.X.Sp 0)
  Wb : ∀ k, Set ((F.Xb k).Sp 0)
  e : F.X.Sp 0 → F.X.Fm 1
  eb : ∀ k, (F.Xb k).Sp 0 → (F.Xb k).Fm 1
  isOpen_W : IsOpen W
  isOpen_Wb : ∀ k, IsOpen (Wb k)
  smooth : IsScSmooth (E := F.X.Sp) (F := F.X.Fm.shift) (F.T.chart.U ∩ W) e
  smoothb : ∀ k, IsScSmooth (E := (F.Xb k).Sp) (F := (F.Xb k).Fm.shift) ((F.Tb k).chart.U ∩ Wb k) (eb k)
  mem : ∀ u ∈ U, F.X.var u ∈ W
  memb : ∀ u ∈ U, ∀ k, F.gb k u ∈ Wb k
  res : ∀ u ∈ U, ∀ k, F.resb k 1 (e (F.X.var u)) = eb k (F.gb k u)

theorem sig_gb_zero (k : Fin 3) : F.sig σ k (F.gb k 0) = 0 := by
  have h : F.gb k 0 = (F.Xb k).center := (F.𝔮 k).varb_zero F.S (F.S' k)
  rw [h, sig, sub_self, map_zero]

/-- The forms `form` and `formb k`. -/
def mkForms (hN : ∀ k, IsScSmooth (E := (F.Xb k).Sp) (F := (F.Xb k).Fm.shift) (F.Tb k).chart.U (Nf k)) {U' : Set (F.X.Var 0)} (hsub : U' ⊆ U) (hs : ∀ u ∈ U', ∀ k, F.sig σ k (F.gb k u) ∈ U) : F.Forms U' where
  W := dom G σ
  Wb := domb G σ
  e := F.form σ Nf
  eb := F.formb σ Nf
  isOpen_W := isOpen_dom G
  isOpen_Wb := isOpen_domb G
  smooth := isScSmooth_form Nf G hN
  smoothb := isScSmooth_formb Nf G hN
  mem u hu k := ⟨(G.varb k (hsub hu)).2, gb_mem_chartU G k (hsub hu), hs u hu k⟩
  memb u hu k := hs u hu k
  res u hu k := resb_form Nf hσ h2 G (hsub hu) (hs u hu) k

include G in
theorem scDeriv_dif (hf : a.S.A.B.IsScFredholmSection a.F) (hyb : ∀ k, a.S.A.X.PObj.levelVal 1 (F.xb k) ∈ a.S.A.X.PObj.smoothSet) (k : Fin 3) {S : ↥(F.cptb hyb k).T →L[ℝ] ↥(F.cptb hyb k).K} (l : LinForm (F.cptb hyb k) a.F S) (hl : Nf k = l.form) (v : F.X.Var 0)
    (hv : scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) U (F.gb k) 0 v ∈ (F.cptb hyb k).T) :
    IsScSmooth (E := F.X.Var) (F := (F.Xb k).Fm) U (dif Nf k) ∧ scDeriv (E := F.X.Var) (F := (F.Xb k).Fm) U (dif Nf k) 0 v = (show (F.Xb k).Fm 0 from (S ⟨_, hv⟩).1) := by
  have h1 := l.scDeriv_sub_form hf G.isOpen G.zero_mem (g := F.gb k) (G.smooth_gb k) ((F.germ G).maps_gb k) ((F.germ G).gb_zero k) v hv
  have h3 : ∀ u, dif Nf k u = (F.cptb hyb k).c.principal a.F (F.gb k u) - (F.cptb hyb k).c.F.toBase 1 (l.form (F.gb k u)) := fun u => by
    unfold dif secb
    rw [hl]
    dsimp only [cptb, chartPtOf, chartPt]
    exact congrArg (fun w : (F.Xb k).Fm 0 => (show (F.Xb k).Fm 0 from (F.Tb k).chart.principal a.F (F.gb k u)) - w) rfl
  have h4 : dif Nf k = fun u => (F.cptb hyb k).c.principal a.F (F.gb k u) - (F.cptb hyb k).c.F.toBase 1 (l.form (F.gb k u)) := funext h3
  exact Eq.mpr (congrArg (fun d : F.X.Var 0 → (F.Xb k).Fm 0 => IsScSmooth (E := F.X.Var) (F := (F.Xb k).Fm) U d ∧ scDeriv (E := F.X.Var) (F := (F.Xb k).Fm) U d 0 v = (show (F.Xb k).Fm 0 from (S ⟨_, hv⟩).1)) h4) h1

include h2 G in
/-- **There are compatible forms with given linearizations**: for elements `S_k` of `Lin(f, x_k)` whose values along the variations are the restrictions of one map, the derivative of `f - e_k` along the variations is `S_k`. -/
theorem exists_forms (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hf : a.S.A.B.IsScFredholmSection a.F) (hyb : ∀ k, a.S.A.X.PObj.levelVal 1 (F.xb k) ∈ a.S.A.X.PObj.smoothSet) {Sb : ∀ k, ↥(F.cptb hyb k).T →L[ℝ] ↥(F.cptb hyb k).K} (hSb : ∀ k, Sb k ∈ (F.cptb hyb k).linSet a.F)
    (hT : ∀ k v, scDeriv (E := F.X.Var) (F := (F.Xb k).Sp) U (F.gb k) 0 v ∈ (F.cptb hyb k).T) {S₀ : F.X.Var 0 → F.X.Fm 0} (hS : ∀ k v, (show (F.Xb k).Fm 0 from (Sb k ⟨_, hT k v⟩).1) = F.resb k 0 (S₀ v)) :
    ∃ (U' : Set (F.X.Var 0)) (_ : F.GermDom U') (_ : U' ⊆ U) (Φ : F.Forms U'), ∀ k, IsScSmooth (E := F.X.Var) (F := (F.Xb k).Fm) U' (fun u => F.secb k (F.gb k u) - (F.Xb k).Fm.toBase 1 (Φ.eb k (F.gb k u))) ∧
      ∀ v, scDeriv (E := F.X.Var) (F := (F.Xb k).Fm) U' (fun u => F.secb k (F.gb k u) - (F.Xb k).Fm.toBase 1 (Φ.eb k (F.gb k u))) 0 v = F.resb k 0 (S₀ v) := by
  choose σ hσ using fun k => F.exists_sig k
  have l := fun k => (nonempty_linForm (hyb k) (hSb k)).some
  let Nf : ∀ k, (F.Xb k).Sp 0 → (F.Xb k).Fm 1 := fun k => (l k).form
  have hN : ∀ k, IsScSmooth (E := (F.Xb k).Sp) (F := (F.Xb k).Fm.shift) (F.Tb k).chart.U (Nf k) := fun k => (l k).isScSmooth_form
  have hc : ∀ᶠ u in 𝓝 (0 : F.X.Var 0), ∀ k, F.sig σ k (F.gb k u) ∈ U := eventually_all.2 fun k => by
    have h1 : ContinuousAt (F.gb k) 0 := (G.smooth_gb k).isSc1.isSc0.continuousOn_base.continuousAt (G.isOpen.mem_nhds G.zero_mem)
    have h3 : ContinuousAt (fun u => F.sig σ k (F.gb k u)) 0 := (continuous_sig k).continuousAt.comp h1
    exact h3.eventually (G.isOpen.mem_nhds ((sig_gb_zero (F := F) (σ := σ) k).symm.subst (motive := fun w => w ∈ U) G.zero_mem))
  obtain ⟨U', G', hU'⟩ := F.exists_germDom (hc.and (G.isOpen.mem_nhds G.zero_mem))
  have hsub : U' ⊆ U := fun u hu => (hU' hu).2
  have hs : ∀ u ∈ U', ∀ k, F.sig σ k (F.gb k u) ∈ U := fun u hu => (hU' hu).1
  have hd := fun k v => scDeriv_dif Nf G hf hyb k (l k) rfl v (hT k v)
  exact ⟨U', G', hsub, mkForms Nf hσ h2 G hN hsub hs, scDeriv_sub_formb Nf hσ h2 G ha hf.isScSmooth.1 G'.isOpen G'.zero_mem hsub hs (fun k => (hd k 0).1) S₀ fun k v => (hd k v).2.trans (hS k v)⟩

end UnionSetup

end SFT
