import GWMemoir.G2C6
import GWMemoir.G2C7
import GWMemoir.P1Zb16

/-!
# Orientations over the charts which agree along the transitions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), read
through the 2021 book, Definitions 6.6.16, 12.5.4 and Theorem 12.5.3.

Let `(Φ_i)` be a family of uniformizers with groups `G_i`, bundle data `D_i : K_i → O_i`, a cocycle
`T` indexed by the transitions, and sections `f_i(q) = lift_q(g_i(q))` which `T` carries to each
other.  Let `o_i` be a choice of orientations `o_i(q) ∈ Or^{f_i}_q` at the smooth points.

* `G2fCov I T L A`: the local strong bundle isomorphism `L : K_i|V → K_j|V'` is given by a family
  `A(q)`, `q ∈ V`, of transitions along which the invariant `λ` is continuous.
* `G2fCov.eqOn`: then `L` carries `f_i` to `f_j`.
* `G2fNat L o`: `o_i(q) = L^*(o_j(L q))` for the smooth `q ∈ V`.
* `G2fGrp o`: every `o_i` is invariant under `G_i`.
* **`G2fAgr o i j`**: every `h ∈ M(Φ_i, Φ_j)` has a neighbourhood `V` of `s(h)` with `L`, `A` as
  above and `G2fNat L o`; the value of `A` at `s(h)` need not be `h`.
* **`G2fAgr.exists_germ`**: with `G2fGrp`, the family can be chosen with `A(s h) = h`.
* `G2fAgr.symm`, `G2fAgr.self`: the condition is symmetric, and holds for `i = j`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.StrongBundle.LocalIso

open GroupoidStr (TransitionSet)

section Chart

variable {C : GroupoidalCategory.{1}} {κ : Type*} {Φ : κ → C.Uniformizer}
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {D : ∀ i, GwIsoBunData (Φ i) (F i)}
  {Λ : Type*} [Group Λ] [TopologicalSpace Λ] (I : G1ycInv Φ Λ) (T : G2cCocycle D)

/-- **`L` is given by the transitions `A(q)`**, `q ∈ V`: `s(A(q)) = q`, `t(A(q)) = L(q)`, the
invariant `λ(A(q))` is continuous, and `L` is `T_{A(q)}` on the fibre over `q`. -/
structure G2fCov {i j : κ} {V : Set (Φ i).O} {V' : Set (Φ j).O}
    (L : LocalIso (D i).B (D j).B V V') (A : (Φ i).O → (Φ i).Trans (Φ j)) : Prop where
  src : ∀ q ∈ V, (A q).src = q
  tgt : ∀ q ∈ V, (A q).tgt = L.ϕ q
  cont : ContinuousOn (fun q => I.lam i j (A q)) V
  fib : ∀ q ∈ V, ∀ (k : (D i).K) (hk : (D i).p k = (A q).src),
    (D j).ι (L.Φ k) = T.T i j (A q) ((D i).fiber (A q).src ⟨k, hk⟩)

/-- The section `f_i(q) = lift_q(g_i(q))` of `K_i → O_i`. -/
abbrev g2fS (g : ∀ i q, (D i).rep.L q) (i : κ) : (Φ i).O → (D i).K := fun q => (D i).lift q (g i q)

/-- `T` carries the values `g_i` to each other. -/
def G2fEq (g : ∀ i q, (D i).rep.L q) : Prop :=
  ∀ i j (h : (Φ i).Trans (Φ j)), T.T i j h (g i h.src) = g j h.tgt

variable {I T} {g : ∀ i q, (D i).rep.L q}

theorem g2f_isSection (i : κ) : IsSection (D i).p (g2fS g i) := fun q => (D i).p_lift q _

theorem G2fCov.comm (hg : G2fEq T g) {i j : κ} {V : Set (Φ i).O} {V' : Set (Φ j).O}
    {L : LocalIso (D i).B (D j).B V V'} {A : (Φ i).O → (Φ i).Trans (Φ j)} (hA : G2fCov I T L A)
    {q : (Φ i).O} (hq : q ∈ V) : L.Φ (g2fS g i q) = g2fS g j (L.ϕ q) := by
  have key : ∀ (q' : (Φ i).O) (hq' : q' = q), L.Φ (g2fS g i q') = g2fS g j (A q).tgt := by
    intro q' hq'
    have hs := hA.src q hq
    have hk : (D i).p (g2fS g i q') = (A q).src := ((D i).p_lift q' _).trans (hq'.trans hs.symm)
    refine (g2c_eq_lift hk ?_ (hA.fib q hq _ hk)).trans ?_
    · rw [L.covers _ (by rw [hk, hs]; exact hq), hk, hs, hA.tgt q hq]
    · have e : (D i).fiber (A q).src ⟨g2fS g i q', hk⟩ = g i (A q).src := by
        obtain rfl : q' = (A q).src := hq'.trans hs.symm
        exact gwIsoBun_fiber_lift _ _ _
      rw [e, hg i j (A q)]
  rw [← hA.tgt q hq]
  exact key q rfl

/-- **`L` carries `f_i` to `f_j`.** -/
theorem G2fCov.eqOn (hg : G2fEq T g) {i j : κ} {V : Set (Φ i).O} {V' : Set (Φ j).O}
    {L : LocalIso (D i).B (D j).B V V'} {A : (Φ i).O → (Φ i).Trans (Φ j)} (hA : G2fCov I T L A) :
    EqOn (g2fS g i) (L.Ψ ∘ g2fS g j ∘ L.ϕ) V :=
  g2c_eqOn_of_comm L (g2f_isSection i) fun _ hq => hA.comm hg hq

/-! ## 1. The action of the groups -/

/-- **The action of `γ ∈ G_i`** on `K_i → O_i` as a local strong bundle isomorphism. -/
def g2fSm (i : κ) (γ : (Φ i).G) : LocalIso (D i).B (D i).B univ univ :=
  (g2c_smul_locIso (D i) γ).toLocalIso (g2c_fibLin_of_map ((D i).isStrongBundleMap_smul γ))

theorem g2fSm_ϕ (i : κ) (γ : (Φ i).G) (q : (Φ i).O) : (g2fSm (D := D) i γ).ϕ q = γ • q := rfl

theorem g2fSm_Φ (i : κ) (γ : (Φ i).G) (k : (D i).K) :
    (g2fSm (D := D) i γ).Φ k = (letI := (D i).actK; γ • k) := rfl

variable (I T) in
theorem g2fSm_cov (i : κ) (γ : (Φ i).G) :
    G2fCov I T (g2fSm (D := D) i γ) fun q => (Φ i).hat (γ, q) where
  src _ _ := rfl
  tgt _ _ := rfl
  cont := (I.hat_cont i γ).continuousOn
  fib q _ k hk := by
    refine ((D i).ι_smul γ k).trans ?_
    refine Eq.trans ?_ (T.T_hat i γ q ((D i).fiber q ⟨k, hk⟩)).symm
    exact congrArg _ ((D i).fiber_of_eq k hk).symm

/-! ## 2. Orientations over the charts -/

variable (hf : ∀ i, (D i).B.IsScFredholmSection (g2fS g i))
  (hsc : ∀ i, (D i).B.HasScPlusSectionsThrough)
  (o : ∀ i q (hs : q ∈ (Φ i).P.smoothSet), Orx (g2fS g i) (hf i) q hs)

/-- **`o_i(q) = L^*(o_j(L q))`** for the smooth points `q ∈ V`. -/
def G2fNat {i j : κ} {V : Set (Φ i).O} {V' : Set (Φ j).O} (L : LocalIso (D i).B (D j).B V V') :
    Prop :=
  ∀ (he : EqOn (g2fS g i) (L.Ψ ∘ g2fS g j ∘ L.ϕ) V) (q : (Φ i).O) (hq : q ∈ V)
    (hs : q ∈ (Φ i).P.smoothSet) (q' : (Φ j).O) (hs' : q' ∈ (Φ j).P.smoothSet) (h : L.ϕ q = q'),
    o i q hs = L.orxViaAt (hf i) (hf j) he (hsc i) (hsc j) hq hs h (o j q' hs')

/-- **Every `o_i` is invariant under `G_i`.** -/
def G2fGrp : Prop := ∀ i γ, G2fNat hf hsc o (g2fSm (D := D) i γ)

variable (I T) in
/-- **The orientations over the charts `i` and `j` agree along the transitions**: for every
`h ∈ M(Φ_i, Φ_j)` there are a neighbourhood `V` of `s(h)` and a local strong bundle isomorphism on
`V`, given by transitions with continuous invariant, which carries `o_j` to `o_i`. -/
def G2fAgr (i j : κ) : Prop :=
  ∀ h : (Φ i).Trans (Φ j), ∃ (V : Set (Φ i).O) (V' : Set (Φ j).O)
    (L : LocalIso (D i).B (D j).B V V') (A : (Φ i).O → (Φ i).Trans (Φ j)),
    h.src ∈ V ∧ G2fCov I T L A ∧ G2fNat hf hsc o L

variable (I T) in
/-- The same with `A(s(h)) = h`. -/
def G2fGerm (i j : κ) : Prop :=
  ∀ h : (Φ i).Trans (Φ j), ∃ (V : Set (Φ i).O) (V' : Set (Φ j).O)
    (L : LocalIso (D i).B (D j).B V V') (A : (Φ i).O → (Φ i).Trans (Φ j)),
    h.src ∈ V ∧ A h.src = h ∧ G2fCov I T L A ∧ G2fNat hf hsc o L

variable {hf hsc o}

/-- The composite of two naturality statements. -/
theorem G2fNat.trans {i j k : κ} {V : Set (Φ i).O} {V' : Set (Φ j).O} {W : Set (Φ j).O}
    {W' : Set (Φ k).O} {L : LocalIso (D i).B (D j).B V V'} {M : LocalIso (D j).B (D k).B W W'}
    (hL : G2fNat hf hsc o L) (hM : G2fNat hf hsc o M)
    (heL : EqOn (g2fS g i) (L.Ψ ∘ g2fS g j ∘ L.ϕ) V)
    (heM : EqOn (g2fS g j) (M.Ψ ∘ g2fS g k ∘ M.ϕ) W) : G2fNat hf hsc o (L.trans M) := by
  intro he q hq hs q'' hs'' h
  have hs' : L.ϕ q ∈ (Φ j).P.smoothSet := (L.mem_smoothSet_iff hq.1).1 hs
  rw [hL heL q hq.1 hs _ hs' rfl, hM heM _ hq.2 hs' q'' hs'' h]
  exact DFunLike.congr_fun (orxViaAt_triangle (L := M) (L₂ := L) (N := L.trans M) (hf i) (hf j)
    (hf k) heM heL he (hsc i) (hsc j) (hsc k) hq.1 hq hs rfl hq.2 h h
    ⟨univ, isOpen_univ, mem_univ _, fun _ _ => rfl, fun _ _ => rfl⟩) (o k q'' hs'')

/-- The inverse of a naturality statement. -/
theorem G2fNat.symm {i j : κ} {V : Set (Φ i).O} {V' : Set (Φ j).O}
    {L : LocalIso (D i).B (D j).B V V'} (hL : G2fNat hf hsc o L)
    (heL : EqOn (g2fS g i) (L.Ψ ∘ g2fS g j ∘ L.ϕ) V) : G2fNat hf hsc o L.symm := by
  intro he q hq hs q' hs' h
  have hq' : q' ∈ V := h ▸ L.base.mapsTo_inv hq
  have h' : L.ϕ q' = q := by rw [← h]; exact L.base.right_inv q hq
  have h1 := L.orxViaAt_symm (a := q') (x := q) (hf i) (hf j) heL he (hsc i) (hsc j) hq' hs' h' h
  rw [h1, hL heL q' hq' hs' q hs h']
  exact (Equiv.symm_apply_apply _ _).symm

/-- **The normalized family**: with the invariance under the groups, `L` can be chosen such that the
transition over `s(h)` is `h`. -/
theorem G2fAgr.exists_germ [IsTopologicalGroup Λ] (hg : G2fEq T g) (hG : G2fGrp hf hsc o) {i j : κ}
    (H : G2fAgr I T hf hsc o i j) : G2fGerm I T hf hsc o i j := by
  intro h
  obtain ⟨V, V', L, A, hV, hA, hN⟩ := H h
  obtain ⟨γ, hγ⟩ := exists_transl (a := A h.src) (b := h) (hA.src _ hV).symm
  have hS := g2fSm_cov I T j γ
  refine ⟨V ∩ L.ϕ ⁻¹' univ, _, L.trans (g2fSm j γ), fun q => transl γ (A q), ⟨hV, mem_univ _⟩, hγ,
    ⟨fun q hq => (transl_src γ (A q)).trans (hA.src q hq.1), fun q hq => ?_, ?_, ?_⟩,
    hN.trans (hG j γ) (hA.eqOn hg) (hS.eqOn hg)⟩
  · rw [transl_tgt, hA.tgt q hq.1]
    rfl
  · have h1 : ContinuousOn (fun q => I.lam j j ((Φ j).hat (γ, L.ϕ q)) * I.lam i j (A q))
        (V ∩ L.ϕ ⁻¹' univ) :=
      ((I.hat_cont j γ).comp_continuousOn
        (L.base.isScSmoothOn.continuousOn.mono inter_subset_left)).mul
        (hA.cont.mono inter_subset_left)
    refine h1.congr fun q hq => ?_
    rw [I.lam_transl, hA.tgt q hq.1]
  · intro q hq k hk
    have hk' : (D i).p k = (A q).src := hk.trans (transl_src γ (A q))
    refine ((D j).ι_smul γ (L.Φ k)).trans ?_
    rw [hA.fib q hq.1 k hk', ← T.T_transl]
    exact T.T_congr rfl _ _ rfl

/-- **Germs of the inverses.** -/
theorem G2fGerm.symm [IsTopologicalGroup Λ] (hg : G2fEq T g) {i j : κ}
    (H : G2fGerm I T hf hsc o i j) : G2fGerm I T hf hsc o j i := by
  intro h
  obtain ⟨V, V', L, A, hV, hAh, hA, hN⟩ := H h.inv
  have hV0 : h.tgt ∈ V := hV
  have hA0 : A h.tgt = h.inv := hAh
  have e0 : L.ϕ h.tgt = h.src := by rw [← hA.tgt _ hV0, hA0]; rfl
  have hV' : h.src ∈ V' := e0 ▸ L.base.mapsTo hV0
  have eg : L.g h.src = h.tgt := by rw [← e0]; exact L.base.left_inv _ hV0
  refine ⟨V', V, L.symm, fun p => (A (L.g p)).inv, hV', ?_, ⟨fun p hp => ?_, fun p hp => ?_, ?_,
    fun p hp k hk => ?_⟩, hN.symm (hA.eqOn hg)⟩
  · change (A (L.g h.src)).inv = h
    rw [eg, hA0]
    exact TransitionSet.inv_inv h
  · change (A (L.g p)).tgt = p
    rw [hA.tgt _ (L.base.mapsTo_inv hp), L.base.right_inv p hp]
  · change (A (L.g p)).src = L.g p
    exact hA.src _ (L.base.mapsTo_inv hp)
  · refine ((hA.cont.comp L.base.isScSmoothOn_inv.continuousOn L.base.mapsTo_inv).inv).congr
      fun p _ => I.lam_inv _
  · have hq := L.base.mapsTo_inv hp
    have hk' : (D j).p k = (A (L.g p)).tgt := hk
    have hkp : (D j).p k = p := by rw [hk', hA.tgt _ hq, L.base.right_inv p hp]
    have hkV : (D j).p k ∈ V' := hkp.symm ▸ hp
    have h1 : (D i).p (L.Ψ k) = (A (L.g p)).src := by
      rw [hA.src _ hq]
      have := L.symm.covers k hkV
      rw [hkp] at this
      exact this
    have h2 := hA.fib _ hq (L.Ψ k) h1
    rw [L.zero.right_inv k hkV] at h2
    have h3 : (D j).fiber (A (L.g p)).tgt ⟨k, hk'⟩ =
        T.T i j (A (L.g p)) ((D i).fiber (A (L.g p)).src ⟨L.Ψ k, h1⟩) :=
      Subtype.ext (((D j).fiber_of_eq k hk').trans h2)
    change (D i).ι (L.Ψ k) = Subtype.val (T.T j i (A (L.g p)).inv
      ((D j).fiber (A (L.g p)).tgt ⟨k, hk'⟩))
    rw [h3, T.T_inv_T]
    exact ((D i).fiber_of_eq _ h1).symm

variable (I) in
/-- **The pairs `(i, i)`.** -/
theorem g2f_agr_self (hG : G2fGrp hf hsc o) (i : κ) : G2fAgr I T hf hsc o i i :=
  fun _ => ⟨univ, univ, g2fSm i 1, _, mem_univ _, g2fSm_cov I T i 1, hG i 1⟩

/-- **All pairs**, from the pairs `i ≠ j` in one of the two orders. -/
theorem g2f_germ_all [IsTopologicalGroup Λ] (hg : G2fEq T g) (hG : G2fGrp hf hsc o)
    (H : ∀ i j, i ≠ j → G2fAgr I T hf hsc o i j ∨ G2fAgr I T hf hsc o j i) (i j : κ) :
    G2fGerm I T hf hsc o i j := by
  by_cases h : i = j
  · subst h
    exact (g2f_agr_self I hG i).exists_germ hg hG
  · exact (H i j h).elim (fun h' => h'.exists_germ hg hG) fun h' => (h'.exists_germ hg hG).symm hg

end Chart

end GWMemoir
