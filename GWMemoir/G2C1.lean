import GWMemoir.G1YC3
import GWMemoir.Torus4ZT2

/-!
# Bundle data over a family of uniformizers with finite groups

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98, the lifted
families and Proposition 3.39), read through the 2021 book, Definitions 8.10 and 17.7.1–17.7.4.

`C` is a groupoidal category, `Φ_i : G_i ⋉ O_i → C`, `i ∈ κ`, a family of uniformizers with finite
groups, and over every `O_i` there is a strong bundle `K_i → O_i` with an action of `G_i` and
fibres `L_i(q)` (`GwIsoBunData`).  With non-trivial groups the linear map between the fibres over
`q ∈ O_i` and `q' ∈ O_j` depends on the isomorphism `Φ_i(q) → Φ_j(q')`, not only on `q` and `q'`.

* **`G2cCocycle D`**: for every transition `h ∈ M(Φ_i, Φ_j)` a continuous linear map
  `T_h : L_i(s h) → L_j(t h)`, multiplicative, with `T` of `Φ̂_i(g, q)` equal to the action of `g`.
  For bundles of forms `T_h` is the pull-back by the inverse of the isomorphism `h`.
* `G2cCocycle.T_unit`, `T_transl`, `T_inv_T`, `T_T_inv`, `TE`: consequences of the two rules.
* **`G2cLoc I T i j`**: through the source of every transition there are `(V, τ, c)` as in
  `G1ycLoc` and a local strong bundle isomorphism `Θ : K_i|V → K_j|τ(V)` over `τ` given by `T` along
  the isomorphisms `Φ_i(q) → Φ_j(τ q)` with `λ = c(q)`.
* `G2cLoc.toLoc`: it contains `G1ycLoc`; `G2cLoc.self`, `G2cLoc.symm`, `G2cLoc.trans`: it holds for
  `i = j`, is symmetric, and may be checked through a third chart.
* `G2cLoc.exists_germ`: the family normalized by `F(s h) = h`.
* `mbLocIso_of_maps`: an `MBLocIso` from strong bundle maps on open sets in both directions.
* **`G2cData`**: the conditions `G1ycData` on the family and `G2cLoc` for `i ≠ j` in one of the two
  orders.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle

noncomputable section

namespace GWMemoir

open GroupoidStr (TransitionSet)

/-! ## 1. The cocycle of a family with groups -/

section Cocycle

variable {C : GroupoidalCategory.{1}} {κ : Type*} {Φ : κ → C.Uniformizer}
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]

/-- **A cocycle indexed by the transitions**: continuous linear maps `T_h : L_i(s h) → L_j(t h)`,
`h ∈ M(Φ_i, Φ_j)`, with `T_{a ∘ b} = T_a T_b`, and `T` of `Φ̂_i(g, q)` equal to the action of
`g`. -/
structure G2cCocycle (D : ∀ i, GwIsoBunData (Φ i) (F i)) where
  /-- The maps `T_h : L_i(s h) → L_j(t h)`. -/
  T : ∀ i j (h : (Φ i).Trans (Φ j)), (D i).rep.L h.src →L[ℝ] (D j).rep.L h.tgt
  /-- `T_{a ∘ b} v = T_a (T_b v)`; the equality `s(a) = t(b)` enters through the vectors of
  `F_j`. -/
  T_comp : ∀ i j k (a : (Φ j).Trans (Φ k)) (b : (Φ i).Trans (Φ j)) (h : a.src = b.tgt)
    (v : (D i).rep.L b.src) (w : (D j).rep.L a.src), (w : F j) = T i j b v →
    (T i k (TransitionSet.comp a b (TransitionSet.mor_composable_of_src_eq_tgt h)) v : F k) =
      T j k a w
  /-- `T_{Φ̂(g, q)} v = g v`. -/
  T_hat : ∀ i (g : (Φ i).G) (q : (Φ i).O) (v : (D i).rep.L q),
    (T i i ((Φ i).hat (g, q)) v : F i) = (D i).rep.act g v

variable {D : ∀ i, GwIsoBunData (Φ i) (F i)} (T : G2cCocycle D)

namespace G2cCocycle

/-- The cocycle of a subfamily. -/
def comap {κ' : Type*} (f : κ' → κ) : G2cCocycle (Φ := Φ ∘ f) fun i => D (f i) where
  T i j := T.T (f i) (f j)
  T_comp i j k := T.T_comp (f i) (f j) (f k)
  T_hat i := T.T_hat (f i)

/-- Equal transitions and equal vectors give equal values. -/
theorem T_congr {i j : κ} {a b : (Φ i).Trans (Φ j)} (h : a = b) (v : (D i).rep.L a.src)
    (w : (D i).rep.L b.src) (hvw : (v : F i) = w) : (T.T i j a v : F j) = T.T i j b w := by
  subst h
  rw [Subtype.ext hvw]

theorem T_unit (i : κ) (q : (Φ i).O) (v : (D i).rep.L q) :
    (T.T i i (TransitionSet.unit q : (Φ i).Trans (Φ i)) v : F i) = v := by
  rw [T.T_congr ((Φ i).hat_one q).symm v v rfl]
  exact (T.T_hat i 1 q v).trans ((D i).rep.act_one v)

/-- `T_{g a} v = g (T_a v)`. -/
theorem T_transl {i j : κ} (g : (Φ j).G) (a : (Φ i).Trans (Φ j)) (v : (D i).rep.L a.src) :
    (T.T i j (transl g a) v : F j) = (D j).rep.act g (T.T i j a v) :=
  (T.T_comp i j j ((Φ j).hat (g, a.tgt)) a rfl v (T.T i j a v) rfl).trans (T.T_hat j g a.tgt _)

theorem T_inv_T {i j : κ} (a : (Φ i).Trans (Φ j)) (v : (D i).rep.L a.src) :
    T.T j i a.inv (T.T i j a v) = v := by
  refine Subtype.ext ((T.T_comp i j i a.inv a rfl v (T.T i j a v) rfl).symm.trans ?_)
  exact (T.T_congr (TransitionSet.inv_comp a) v v rfl).trans (T.T_unit i a.src v)

theorem T_T_inv {i j : κ} (a : (Φ i).Trans (Φ j)) (w : (D j).rep.L a.tgt) :
    T.T i j a (T.T j i a.inv w) = w := by
  refine Subtype.ext ((T.T_comp j i j a a.inv rfl w (T.T j i a.inv w) rfl).symm.trans ?_)
  exact (T.T_congr (TransitionSet.comp_inv a) w w rfl).trans (T.T_unit j a.tgt w)

/-- `T_a` as a topological linear isomorphism `L_i(s a) ≃L L_j(t a)`. -/
def TE {i j : κ} (a : (Φ i).Trans (Φ j)) : (D i).rep.L a.src ≃L[ℝ] (D j).rep.L a.tgt :=
  ContinuousLinearEquiv.equivOfInverse (T.T i j a) (T.T j i a.inv) (T.T_inv_T a) (T.T_T_inv a)

@[simp] theorem TE_apply {i j : κ} (a : (Φ i).Trans (Φ j)) (v : (D i).rep.L a.src) :
    T.TE a v = T.T i j a v := rfl

end G2cCocycle

/-! ## 2. The local condition -/

variable {Λ : Type*} [Group Λ] [TopologicalSpace Λ]

/-- **The local condition of the pair `(i, j)`**: for every `h ∈ M(Φ_i, Φ_j)` there are an open
`V ∋ s(h)`, a map `τ`, a function `c`, continuous on `V`, and a local strong bundle isomorphism
`Θ : K_i|V → K_j|τ(V)` over `τ`, such that for `q ∈ V` there is an isomorphism
`a : Φ_i(q) → Φ_j(τ q)` with `λ(a) = c(q)` and `Θ = T_a` on the fibre over `q`.  The value at
`s(h)` need not be `h`. -/
def G2cLoc (I : G1ycInv Φ Λ) (T : G2cCocycle D) (i j : κ) : Prop :=
  ∀ h : (Φ i).Trans (Φ j), ∃ (V : Set (Φ i).O) (τ : (Φ i).O → (Φ j).O) (c : (Φ i).O → Λ)
    (Θ : (D i).K → (D j).K), h.src ∈ V ∧ MBLocIso (D i).B (D j).B τ Θ V (τ '' V) ∧
    ContinuousOn c V ∧
      ∀ q ∈ V, ∃ a : (Φ i).Trans (Φ j), a.src = q ∧ a.tgt = τ q ∧ I.lam i j a = c q ∧
        ∀ (k : (D i).K) (hk : (D i).p k = a.src),
          (D j).ι (Θ k) = T.T i j a ((D i).fiber a.src ⟨k, hk⟩)

variable {I : G1ycInv Φ Λ} {T}

/-- The local condition of the bundle contains the local transition property of the bases. -/
theorem G2cLoc.toLoc {i j : κ} (hL : G2cLoc I T i j) : G1ycLoc I i j := fun h => by
  obtain ⟨V, τ, c, Θ, hs, hl, hc, ha⟩ := hL h
  obtain ⟨g, hg⟩ := hl.base
  exact ⟨V, τ, g, c, hl.isOpen, hs, hg, hc, fun q hq =>
    let ⟨a, h1, h2, h3, _⟩ := ha q hq
    ⟨a, h1, h2, h3⟩⟩

/-- **The pairs `(i, i)`**: `τ = id`, `Θ = id`. -/
theorem G2cLoc.self (i : κ) : G2cLoc I T i i := fun h =>
  ⟨univ, id, fun _ => 1, id, mem_univ _, by rw [image_id]; exact MBLocIso.id _,
    continuousOn_const, fun q _ => ⟨TransitionSet.unit q, rfl, rfl, I.lam_unit i q, fun k hk =>
      (((T.T_unit i q _).trans ((D i).fiber_of_eq k hk))).symm⟩⟩

/-- The action of `g ∈ G_i` on `K_i` is a local strong bundle isomorphism over all of `O_i`. -/
theorem g2c_smul_locIso {Φ₀ : C.Uniformizer} {F₀ : Type 1} [NormedAddCommGroup F₀]
    [NormedSpace ℝ F₀] (D₀ : GwIsoBunData Φ₀ F₀) (g : Φ₀.G) :
    MBLocIso D₀.B D₀.B (fun q => g • q) (fun k => g • k) univ univ :=
  .of_isoOn (h := D₀.isStrongBundleMap_smul g) <|
    isStrongBundleIsoOn_univ_of_inverse (D₀.isStrongBundleMap_smul g)
      (D₀.isStrongBundleMap_smul g⁻¹) (Φ₀.smooth_smul g) (Φ₀.smooth_smul g⁻¹)
      (fun x => inv_smul_smul g x) (fun x => smul_inv_smul g x) (fun y => inv_smul_smul g y)
      (fun y => smul_inv_smul g y)

/-- **The family of transitions through `h` with its bundle map**, normalized by
`F(s(h)) = h`. -/
theorem G2cLoc.exists_germ [IsTopologicalGroup Λ] {i j : κ} (hL : G2cLoc I T i j)
    (h : (Φ i).Trans (Φ j)) :
    ∃ (V : Set (Φ i).O) (F : (Φ i).O → (Φ i).Trans (Φ j)) (Θ : (D i).K → (D j).K),
      IsOpen V ∧ h.src ∈ V ∧ F h.src = h ∧ (∀ q ∈ V, (F q).src = q) ∧
      MBLocIso (D i).B (D j).B (fun q => (F q).tgt) Θ V ((fun q => (F q).tgt) '' V) ∧
      ContinuousOn (fun q => I.lam i j (F q)) V ∧
      ∀ q ∈ V, ∀ (k : (D i).K) (hk : (D i).p k = (F q).src),
        (D j).ι (Θ k) = T.T i j (F q) ((D i).fiber (F q).src ⟨k, hk⟩) := by
  classical
  obtain ⟨V, τ, c, Θ, hsV, hl, hc, ha⟩ := hL h
  choose a hs ht hlam hΘ using ha
  obtain ⟨γ, hγ⟩ := exists_transl (a := a h.src hsV) (b := h) (hs _ hsV).symm
  let F : (Φ i).O → (Φ i).Trans (Φ j) := fun q => if hq : q ∈ V then transl γ (a q hq) else h
  have hF : ∀ q (hq : q ∈ V), F q = transl γ (a q hq) := fun q hq => dif_pos hq
  have hFt : EqOn ((fun y => γ • y) ∘ τ) (fun q => (F q).tgt) V := fun q hq => by
    simp only [hF q hq, transl_tgt, ht q hq, Function.comp_apply]
  have hl' := ((g2c_smul_locIso (D j) γ).restrict hl.isOpen' (subset_univ _)).comp hl
  rw [← image_comp] at hl'
  have hl'' := hl'.congr hFt (fun _ _ => rfl)
  rw [hFt.image_eq] at hl''
  refine ⟨V, F, _, hl.isOpen, hsV, by rw [hF _ hsV, hγ],
    fun q hq => by rw [hF q hq, transl_src, hs q hq], hl'', ?_, ?_⟩
  · obtain ⟨g, hg⟩ := hl.base
    have h1 : ContinuousOn (fun q => I.lam j j ((Φ j).hat (γ, τ q)) * c q) V :=
      ((I.hat_cont j γ).comp_continuousOn hg.isScSmoothOn.continuousOn).mul hc
    refine h1.congr fun q hq => ?_
    simp only [hF q hq, I.lam_transl, ht q hq, hlam q hq]
  · intro q hq k hk
    have hk' : (D i).p k = (a q hq).src := by rw [hk, hF q hq, transl_src]
    refine ((D j).ι_smul γ (Θ k)).trans ?_
    rw [hΘ q hq k hk', ← T.T_transl]
    exact T.T_congr (hF q hq).symm _ _
      (((D i).fiber_of_eq k hk').trans ((D i).fiber_of_eq k hk).symm)

/-- The bundle map of a normalized family in terms of `lift`. -/
theorem g2c_eq_lift {i j : κ} {a : (Φ i).Trans (Φ j)} {k : (D i).K} {k' : (D j).K}
    (hk : (D i).p k = a.src) (hp : (D j).p k' = a.tgt)
    (hι : (D j).ι k' = T.T i j a ((D i).fiber a.src ⟨k, hk⟩)) :
    k' = (D j).lift a.tgt (T.T i j a ((D i).fiber a.src ⟨k, hk⟩)) :=
  (D j).ext (hp.trans ((D j).p_lift _ _).symm) (hι.trans ((D j).ι_lift _ _).symm)

/-- **The local condition is symmetric.** -/
theorem G2cLoc.symm [IsTopologicalGroup Λ] {i j : κ} (hL : G2cLoc I T i j) : G2cLoc I T j i := by
  intro h
  obtain ⟨V, F, Θ, hV, hsV, hFs, hsrc, hl, hc, hΘ⟩ := hL.exists_germ h.inv
  have hsV' : h.tgt ∈ V := hsV
  have hFs' : F h.tgt = h.inv := hFs
  obtain ⟨g, hd⟩ := hl.base
  obtain ⟨Ψ, hΨ⟩ := hl.zero
  have hi : g '' ((fun q => (F q).tgt) '' V) = V := hd.symm.image_eq
  refine ⟨(fun q => (F q).tgt) '' V, g, fun p => (I.lam i j (F (g p)))⁻¹, Ψ,
    ⟨h.tgt, hsV', ?_⟩, ?_, ?_, ?_⟩
  · change (F h.tgt).tgt = h.src
    rw [hFs']
    rfl
  · rw [hi]
    exact hl.symm_of hd.mapsTo_inv hd.right_inv hΨ.mapsTo_inv hΨ.right_inv
  · exact (hc.comp hd.isScSmoothOn_inv.continuousOn hd.mapsTo_inv).inv
  · rintro _ ⟨q, hq, rfl⟩
    have e : g (F q).tgt = q := hd.left_inv q hq
    refine ⟨(F q).inv, rfl, ?_, ?_, fun k hk => ?_⟩
    · change (F q).src = g (F q).tgt
      rw [e, hsrc q hq]
    · change I.lam j i (F q).inv = (I.lam i j (F (g (F q).tgt)))⁻¹
      rw [I.lam_inv, e]
    · have hk' : (D j).p k = (F q).tgt := hk
      have hkU : (D j).p k ∈ (fun q => (F q).tgt) '' V := hk' ▸ mem_image_of_mem _ hq
      have h1 : (D i).p (Ψ k) = (F q).src := by
        rw [hl.P_inv hd hΨ hkU, hk', e, hsrc q hq]
      have h2 := hΘ q hq (Ψ k) h1
      rw [hΨ.right_inv k hkU] at h2
      have h3 : (D j).fiber (F q).tgt ⟨k, hk'⟩ =
          T.T i j (F q) ((D i).fiber (F q).src ⟨Ψ k, h1⟩) :=
        Subtype.ext (((D j).fiber_of_eq k hk').trans h2)
      change (D i).ι (Ψ k) = Subtype.val (T.T j i (F q).inv ((D j).fiber (F q).tgt ⟨k, hk'⟩))
      rw [h3, T.T_inv_T]
      exact ((D i).fiber_of_eq _ h1).symm

/-- **The local condition through a third chart** which meets the common objects. -/
theorem G2cLoc.trans [IsTopologicalGroup Λ] {i j k : κ} (hij : G2cLoc I T i j)
    (hjk : G2cLoc I T j k)
    (hm : ∀ a : (Φ i).Trans (Φ k), ∃ b : (Φ i).Trans (Φ j), b.src = a.src) : G2cLoc I T i k := by
  intro h
  obtain ⟨b, hb⟩ := hm h
  let e : (Φ j).Trans (Φ k) := TransitionSet.comp h b.inv
    (TransitionSet.mor_composable_of_src_eq_tgt hb.symm)
  obtain ⟨V, F, Θ, hV, hsV, hFs, hsrc, hl, hc, hΘ⟩ := hij.exists_germ b
  obtain ⟨V', F', Θ', hV', hsV', hFs', hsrc', hl', hc', hΘ'⟩ := hjk.exists_germ e
  have hcont : ContinuousOn (fun q => (F q).tgt) V :=
    let ⟨_, hd⟩ := hl.base
    hd.isScSmoothOn.continuousOn
  set W := V ∩ (fun q => (F q).tgt) ⁻¹' V'
  have hWo : IsOpen W := hcont.isOpen_inter_preimage hV hV'
  have hl₁ := hl.restrict hWo inter_subset_left
  have hl₂ := (hl'.restrict hl₁.isOpen' (by rintro _ ⟨q, hq, rfl⟩; exact hq.2)).comp hl₁
  rw [← image_comp] at hl₂
  refine ⟨W, (fun p => (F' p).tgt) ∘ fun q => (F q).tgt,
    fun q => I.lam j k (F' (F q).tgt) * I.lam i j (F q), Θ' ∘ Θ, ⟨hb ▸ hsV, ?_⟩, hl₂,
    (hc'.comp (hcont.mono inter_subset_left) fun q hq => hq.2).mul (hc.mono inter_subset_left),
    fun q hq => ?_⟩
  · change (F h.src).tgt ∈ V'
    rw [← hb, hFs]
    exact hsV'
  · have hqs : (F' (F q).tgt).src = (F q).tgt := hsrc' _ hq.2
    refine ⟨TransitionSet.comp (F' (F q).tgt) (F q)
      (TransitionSet.mor_composable_of_src_eq_tgt hqs), hsrc q hq.1, rfl,
      I.lam_comp i j k _ _ hqs, fun x hx => ?_⟩
    have hx' : (D i).p x = (F q).src := hx
    have hpx : (D j).p (Θ x) = (F' (F q).tgt).src := by
      rw [hl.covers x (by rw [hx', hsrc q hq.1]; exact hq.1), hx', hsrc q hq.1, hqs]
    refine (hΘ' _ hq.2 (Θ x) hpx).trans ?_
    exact (T.T_comp i j k _ _ hqs ((D i).fiber (F q).src ⟨x, hx'⟩) _
      (((D j).fiber_of_eq _ hpx).trans (hΘ q hq.1 x hx'))).symm

/-! ## 3. The conditions -/

/-- **The conditions on a family of uniformizers with bundle data**: the conditions of `G1ycData`
on the family, and the local condition of the bundles for `i ≠ j` in one of the two orders. -/
structure G2cData (I : G1ycInv Φ Λ) (T : G2cCocycle D) : Prop where
  /-- The conditions on the family of uniformizers. -/
  base : G1ycData Φ I
  /-- The local condition of the bundles, for `i ≠ j` in one of the two orders. -/
  loc : ∀ i j, i ≠ j → G2cLoc I T i j ∨ G2cLoc I T j i

theorem G2cData.loc_all [IsTopologicalGroup Λ] (H : G2cData I T) (i j : κ) : G2cLoc I T i j := by
  by_cases h : i = j
  · subst h
    exact .self i
  · exact (H.loc i j h).elim id fun h' => h'.symm

/-- The conditions without the local transition property of the bases, which is contained in the
local condition of the bundles. -/
theorem G2cData.mk' (cov : G1ycCov Φ) (loc : ∀ i j, i ≠ j → G2cLoc I T i j ∨ G2cLoc I T j i)
    (closed : G1ycClosed Φ) (pf : G1ycPF Φ) (sc : ∀ i, SecondCountableTopology (Φ i).O)
    (tf : ∀ i (y : (Φ i).P.SmoothLevel), IsTangentFaithfulAt (Φ i) y) : G2cData I T :=
  ⟨⟨cov, fun i j h => (loc i j h).imp G2cLoc.toLoc G2cLoc.toLoc, closed, pf, sc, tf⟩, loc⟩

end Cocycle

/-! ## 4. Local strong bundle isomorphisms from maps in both directions -/

section Maps

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {X' : Type*} [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX' : MPolyfold X'}
  {Y' : Type*} [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P' : Y' → X'}
  [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})]
  {B : StrongBundle PX P} {B' : StrongBundle PX' P'}

/-- **A local strong bundle isomorphism from maps in both directions**: `(f, Φ)` over the open set
`U` and `(g, Ψ)` over the open set `U'` cover each other, are sc-smooth on `[0]` and, through maps
of the `[1]`-parts, on `[1]`, and are inverse to each other. -/
theorem mbLocIso_of_maps {f : X → X'} {g : X' → X} {Φ : Y → Y'} {Ψ : Y' → Y} {U : Set X}
    {U' : Set X'} (hf : MapsTo f U U') (hg : MapsTo g U' U)
    (hsf : PX.IsScSmoothOn PX' f U) (hsg : PX'.IsScSmoothOn PX g U')
    (hΦ : ∀ y, P y ∈ U → P' (Φ y) = f (P y)) (hΨ : ∀ y', P' y' ∈ U' → P (Ψ y') = g (P' y'))
    (hΨΦ : ∀ y, P y ∈ U → Ψ (Φ y) = y) (hΦΨ : ∀ y', P' y' ∈ U' → Φ (Ψ y') = y')
    (hgf : ∀ x ∈ U, g (f x) = x) (hfg : ∀ x' ∈ U', f (g x') = x')
    (h0 : B.toMPolyfold0.IsScSmoothOn B'.toMPolyfold0 Φ (P ⁻¹' U))
    (h0' : B'.toMPolyfold0.IsScSmoothOn B.toMPolyfold0 Ψ (P' ⁻¹' U'))
    {Φ₁ : B.One → B'.One} {Ψ₁ : B'.One → B.One}
    (hΦ₁ : ∀ u, P (B.oneVal u) ∈ U → B'.oneVal (Φ₁ u) = Φ (B.oneVal u))
    (hΨ₁ : ∀ w, P' (B'.oneVal w) ∈ U' → B.oneVal (Ψ₁ w) = Ψ (B'.oneVal w))
    (h1 : B.toMPolyfold1.IsScSmoothOn B'.toMPolyfold1 Φ₁ ((P ∘ B.oneVal) ⁻¹' U))
    (h1' : B'.toMPolyfold1.IsScSmoothOn B.toMPolyfold1 Ψ₁ ((P' ∘ B'.oneVal) ⁻¹' U')) :
    MBLocIso B B' f Φ U U' := by
  have m0 : MapsTo Φ (P ⁻¹' U) (P' ⁻¹' U') := fun y hy => by
    change P' (Φ y) ∈ U'
    rw [hΦ y hy]; exact hf hy
  have m0' : MapsTo Ψ (P' ⁻¹' U') (P ⁻¹' U) := fun y hy => by
    change P (Ψ y) ∈ U
    rw [hΨ y hy]; exact hg hy
  have m1 : MapsTo Φ₁ ((P ∘ B.oneVal) ⁻¹' U) ((P' ∘ B'.oneVal) ⁻¹' U') := fun u hu => by
    change P' (B'.oneVal (Φ₁ u)) ∈ U'
    rw [hΦ₁ u hu]; exact m0 hu
  have m1' : MapsTo Ψ₁ ((P' ∘ B'.oneVal) ⁻¹' U') ((P ∘ B.oneVal) ⁻¹' U) := fun u hu => by
    change P (B.oneVal (Ψ₁ u)) ∈ U
    rw [hΨ₁ u hu]; exact m0' hu
  refine ⟨hΦ, ⟨g, hsf, hsg, hf, hg, hgf, hfg⟩, ⟨Ψ, h0, h0', m0, m0', hΨΦ, hΦΨ⟩,
    ⟨Φ₁, Ψ₁, hΦ₁, h1, h1', m1, m1', fun u hu => B.oneVal_injective ?_,
      fun w hw => B'.oneVal_injective ?_⟩⟩
  · rw [hΨ₁ _ (m1 hu), hΦ₁ u hu, hΨΦ _ hu]
  · rw [hΦ₁ _ (m1' hw), hΨ₁ w hw, hΦΨ _ hw]

end Maps

end GWMemoir
