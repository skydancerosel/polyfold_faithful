import GWMemoir.General.DomainFamilyFrozenFamily
import GWMemoir.General.DomainFamilyUnfreeze
import GWMemoir.General.DomainFamilyUniversalGerms
import GWMemoir.General.IndexVectorFields

/-!
# The local universal property

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Theorems 2.13 and 2.19, pp. 20–28.

Let `(a, v) ↦ α_{(a, v)}` be the family of a good deformation, `o₀ = (a₀, v₀)`, and let the partial Kodaira differential
at `o₀` be bijective.  Then the surfaces which are glued from `Y = α_{o₀}` with small parameters `b` and structures
`k` near the one of `Y` are isomorphic to members `α_{μ(k, b)}` of the family, where `μ(j, 0) = o₀`.  On the frozen
pairs and for `v` the map `μ` is given by the solution for the frozen family; at the other pairs
`c(a) = c(b) λ`, `λ ≠ 0`.

## Main results

* `LocalFamily.eventually_addPar`, `LocalFamily.eventually_frozenJ_agreesOn`.
* **`LocalFamily.represents_frozenJ`**: the frozen family represents `H¹(Y)`.
* `LocalFamily.newPar`: the parameter `(a, v)`; `LocalFamily.par_newPar`.
* **`LocalFamily.localUniversal_of_bijective`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open SmallDiskStructure FrozenBase

/-! ### The nodal pairs -/

namespace FrozenBase

variable {m : ℕ} {X Y : NodalSurface m} {B : FrozenBase X Y}

lemma upEdge_node (y : nodalPts Y) : B.upEdge (nodeOf y) = nodeOf (B.up y) := by
  rw [upEdge]
  have h := (exists_nodeOf (nodeOf y)).choose_spec
  set y' := (exists_nodeOf (nodeOf y)).choose
  rcases nodeOf_eq_iff.1 h with h | h
  · rw [h]
  · rw [h, up_partner]; exact nodeOf_eq_iff.2 (Or.inr rfl)

lemma upEdge_injective : Injective B.upEdge := fun e e' h => by
  obtain ⟨y, rfl⟩ := exists_nodeOf e
  obtain ⟨y', rfl⟩ := exists_nodeOf e'
  rw [upEdge_node, upEdge_node] at h
  rcases nodeOf_eq_iff.1 h with h | h
  · rw [up_injective h]
  · rw [← up_partner] at h
    rw [up_injective h]; exact nodeOf_eq_iff.2 (Or.inr rfl)

lemma c₀_upEdge (e : Y.nodes) : B.c₀.1 (B.upEdge e) = 0 := by
  obtain ⟨y, rfl⟩ := exists_nodeOf e
  rw [upEdge_node]; exact B.up_eq_zero y

end FrozenBase

namespace LocalFamily

variable {L : Type} {α : MarkedSurface L} {F : LocalFamily α} {κ : GluingProfile} (hs : F.Short κ) (o₀ : F.O)

/-! ### The frozen family represents `H¹` -/

lemma eventually_addPar : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E), ∃ h : addPar o₀ w ∈ F.O,
    (F.gpar κ ⟨_, h⟩).2.1 ∈ (frozenTwist hs o₀).V := by
  have h1 : ∀ᶠ o : F.Param in 𝓝 o₀.1, ∃ h : o ∈ F.O, (F.gpar κ ⟨o, h⟩).2.1 ∈ (frozenTwist hs o₀).V := by
    have := eventually_gpar_mem hs o₀
    rw [nhds_subtype, eventually_comap] at this
    filter_upwards [this, F.isOpen_O.mem_nhds o₀.2] with o h2 h3
    exact ⟨h3, h2 ⟨o, h3⟩ rfl⟩
  exact (contDiff_addPar o₀).continuous.continuousAt.eventually (by rw [addPar_zero]; exact h1)

lemma eventually_frozenJ_agreesOn : ∀ᶠ w in 𝓝 (0 : F.Npar o₀ × F.𝔡.E),
    (frozenBase hs o₀).discs.AgreesOn (frozenJ hs o₀ w) := by
  filter_upwards [eventually_addPar hs o₀] with w ⟨h, h'⟩
  rw [show frozenJ hs o₀ w = _ from dif_pos h]
  exact K_agreesOn (frozenTwist hs o₀) h'

/-- **The frozen family represents `H¹(Y)`** if the partial Kodaira differential is bijective. -/
theorem represents_frozenJ (hα : α.Admissible) (hst : (F.surf κ o₀).IsStable)
    (hbij : Bijective (frozenFamily hs o₀).pks) :
    Represents (F.surf κ o₀).Z (ksHalf (frozenJ hs o₀) (eventually_smoothJ_frozenJ hs o₀).self_of_nhds) := by
  refine represents_ksHalf ?_ _ hbij
  rw [frozenJ_zero]
  intro V hV h
  exact ((prop_2_5 L) (F.surf κ o₀) (F.admissible hα κ o₀) hst).1 V hV h

/-! ### The new parameters -/

/-- The parameter `(a₀ + b, v₀ + w)`, with the values `u` at the unglued pairs of `α_{o₀}`. -/
def newPar (w : F.Npar o₀ × F.𝔡.E) (u : (F.surf κ o₀).X.nodes → ℂ) : F.Param :=
  (o₀.1.1 + w.1.1 + extend (frozenBase hs o₀).upEdge u 0, o₀.1.2 + w.2)

lemma contDiff_extend {ι ι' : Type} [Fintype ι] [Fintype ι'] (g : ι → ι') :
    ContDiff ℝ ∞ (fun u : ι → ℂ => extend g u (0 : ι' → ℂ)) := by
  classical
  refine contDiff_pi.2 fun e => ?_
  by_cases h : ∃ i, g i = e
  · simp only [extend_def, dif_pos h]; exact contDiff_apply ℝ ℂ _
  · simp only [extend_def, dif_neg h]; exact contDiff_const

lemma contDiff_newPar : ContDiff ℝ ∞
    (fun z : (F.Npar o₀ × F.𝔡.E) × ((F.surf κ o₀).X.nodes → ℂ) => newPar hs o₀ z.1 z.2) :=
by
  have h1 : ContDiff ℝ ∞ (fun z : (F.Npar o₀ × F.𝔡.E) × ((F.surf κ o₀).X.nodes → ℂ) => addPar o₀ z.1) :=
    (contDiff_addPar o₀).comp contDiff_fst
  exact ((contDiff_fst.comp h1).add ((contDiff_extend (frozenBase hs o₀).upEdge).comp contDiff_snd)).prodMk
    (contDiff_snd.comp h1)

lemma newPar_zero : newPar hs o₀ 0 0 = o₀.1 := by
  have h : extend (frozenBase hs o₀).upEdge (0 : (F.surf κ o₀).X.nodes → ℂ) 0 = 0 := by
    funext e; classical
    rw [extend_def]; split_ifs <;> rfl
  rw [newPar, h, add_zero]; exact addPar_zero o₀

lemma a_upEdge (e : (F.surf κ o₀).X.nodes) : o₀.1.1 ((frozenBase hs o₀).upEdge e) = 0 := by
  have h := c₀_upEdge (B := frozenBase hs o₀) e
  have h1 : (innerPar twoScale (F.c κ o₀)).1 ((frozenBase hs o₀).upEdge e) = 0 := h
  rw [innerPar_val (hs o₀), mul_eq_zero, or_iff_right (pow_ne_zero 2 twoScale.ne_zero), c, κ.par_val,
    GluingProfile.const_eq_zero_iff] at h1
  exact h1

lemma newPar_upEdge (w : F.Npar o₀ × F.𝔡.E) (u : (F.surf κ o₀).X.nodes → ℂ) (e : (F.surf κ o₀).X.nodes) :
    (newPar hs o₀ w u).1 ((frozenBase hs o₀).upEdge e) = u e := by
  change o₀.1.1 _ + w.1.1 _ + extend (frozenBase hs o₀).upEdge u (0 : α.X.nodes → ℂ) _ = _
  rw [a_upEdge, w.1.2 _ (a_upEdge hs o₀ e), upEdge_injective.extend_apply]; simp

lemma newPar_frozen (w : F.Npar o₀ × F.𝔡.E) (u : (F.surf κ o₀).X.nodes → ℂ) {x : nodalPts α.X}
    (hx : (frozenBase hs o₀).c₀.at' x ≠ 0) : (newPar hs o₀ w u).1 (nodeOf x) = (addPar o₀ w).1 (nodeOf x) := by
  change o₀.1.1 _ + w.1.1 _ + extend (frozenBase hs o₀).upEdge u (0 : α.X.nodes → ℂ) _ = o₀.1.1 _ + w.1.1 _
  rw [extend_apply', Pi.zero_apply, add_zero]
  rintro ⟨e, he⟩
  exact hx ((congrArg (frozenBase hs o₀).c₀.1 he).symm.trans (c₀_upEdge e))

/-- **The parameters at the unglued pairs** of the member of the family with the parameter `newPar`. -/
lemma par_newPar {o : F.O} {w : F.Npar o₀ × F.𝔡.E} {u : (F.surf κ o₀).X.nodes → ℂ} (h : o.1 = newPar hs o₀ w u)
    (e : (F.surf κ o₀).X.nodes) : ((frozenBase hs o₀).par (innerPar twoScale (F.c κ o))).1 e =
      (twoScale.1 : ℂ) ^ 2 * κ.const (u e) := by
  change (innerPar twoScale (F.c κ o)).1 ((frozenBase hs o₀).upEdge e) = _
  rw [innerPar_val (hs o), c, κ.par_val]
  change _ * κ.const (o.1.1 _) = _
  rw [h, newPar_upEdge]

/-- The structure on `Y` for the parameter `newPar` is the one of the frozen family. -/
lemma K_newPar {o : F.O} {w : F.Npar o₀ × F.𝔡.E} {u : (F.surf κ o₀).X.nodes → ℂ} (h : o.1 = newPar hs o₀ w u)
    (hV : (F.gpar κ o).2.1 ∈ (frozenTwist hs o₀).V) (hw : addPar o₀ w ∈ F.O)
    (hw' : (F.gpar κ ⟨_, hw⟩).2.1 ∈ (frozenTwist hs o₀).V) :
    K (frozenTwist hs o₀) (F.gpar κ o) = frozenJ hs o₀ w := by
  rw [show frozenJ hs o₀ w = _ from dif_pos hw]
  refine K_congr _ hV hw' (congrArg F.𝔡.j ?_) fun x hx => ?_
  · change o.1.2 = o₀.1.2 + w.2
    rw [h]; rfl
  · refine (innerPar_at (hs o) x).trans (Eq.trans ?_ (innerPar_at (hs ⟨_, hw⟩) x).symm)
    change _ * (κ.par (F.a o)).1 (nodeOf x) = _ * (κ.par (F.a ⟨_, hw⟩)).1 (nodeOf x)
    rw [κ.par_val, κ.par_val]
    change _ * κ.const (o.1.1 _) = _ * κ.const ((addPar o₀ w).1 _)
    rw [h, newPar_frozen hs o₀ w u hx]

/-! ### The germ -/

/-- **The local universal property** at a parameter where the partial Kodaira differential is bijective. -/
theorem localUniversal_of_bijective (hα : α.Admissible) (hst : (F.surf κ o₀).IsStable)
    (hbij : Bijective (frozenFamily hs o₀).pks) : LocalUniversal κ F o₀ := by
  classical
  intro 𝒟' hM
  have hadm := F.admissible hα κ o₀
  set B := frozenBase hs o₀ with hB
  set T := frozenTwist hs o₀ with hT
  have hZ : (F.surf κ o₀).Z.Finite := hadm.finite.union (finite_nodalPts _)
  have : Nonempty (F.surf κ o₀).X.S := glued_nonempty F.𝒟 (F.c κ o₀)
  -- the parameters of the glued surfaces
  let g : LocalPar 𝒟' → GluePar 𝒟' := fun t => (t.1, κ.par t.2)
  have hg : Continuous g := continuous_fst.prodMk (κ.continuous_par.comp continuous_snd)
  obtain ⟨ν, lam, c', f, hν0, hf0, hgerm⟩ := exists_isomorphisms_glued (𝒟 := 𝒟') (𝒟₁ := B.discs) hZ
    subset_union_right (fun i => i.elim0) (frozenJ_zero hs o₀) (eventually_smoothJ_frozenJ hs o₀)
    (represents_frozenJ hs o₀ hα hst hbij) (eventually_frozenJ_agreesOn hs o₀) (t₀ := g (localBase 𝒟')) rfl
    (congrArg Subtype.val (κ.par_zero (X := (F.surf κ o₀).X)))
  have hgerm' : ∀ᶠ t in 𝓝 (localBase 𝒟'), IsGluedGermAt 𝒟' B.discs (F.surf κ o₀).Z (frozenJ hs o₀) ν lam c' f (g t) :=
    hg.continuousAt.eventually hgerm
  -- the values at the unglued pairs
  let u : LocalPar 𝒟' → (F.surf κ o₀).X.nodes → ℂ := fun t e => κ.mul (t.2.1 e, lam (g t) e / (twoScale.1 : ℂ) ^ 2)
  let P : LocalPar 𝒟' → F.Param := fun t => newPar hs o₀ (ν (g t)) (u t)
  let μ : LocalPar 𝒟' → F.O := fun t => if h : P t ∈ F.O then ⟨P t, h⟩ else o₀
  have hl : (twoScale.1 : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 twoScale.ne_zero
  have hval : ∀ {t}, IsGluedGermAt 𝒟' B.discs (F.surf κ o₀).Z (frozenJ hs o₀) ν lam c' f (g t) → ∀ e,
      lam (g t) e / (twoScale.1 : ℂ) ^ 2 ≠ 0 ∧ ‖κ.const (t.2.1 e) * (lam (g t) e / (twoScale.1 : ℂ) ^ 2)‖ < 1 ∧
        (twoScale.1 : ℂ) ^ 2 * κ.const (u t e) = (c' (g t)).1 e := fun {t} ht e => by
    have h1 : (c' (g t)).1 e = κ.const (t.2.1 e) * lam (g t) e := by rw [ht.par e, ← κ.par_val]
    have h2 : lam (g t) e / (twoScale.1 : ℂ) ^ 2 ≠ 0 := div_ne_zero (ht.ne e) hl
    have h3 : κ.const (t.2.1 e) * (lam (g t) e / (twoScale.1 : ℂ) ^ 2) = (c' (g t)).1 e / (twoScale.1 : ℂ) ^ 2 := by
      rw [h1, mul_div_assoc]
    have h4 : ‖κ.const (t.2.1 e) * (lam (g t) e / (twoScale.1 : ℂ) ^ 2)‖ < 1 := by
      rw [h3, norm_div]
      have h5 : (1 : ℝ) ≤ ‖(twoScale.1 : ℂ) ^ 2‖ := by simp only [twoScale]; norm_num
      exact (div_le_self (norm_nonneg _) h5).trans_lt ((c' (g t)).2 e)
    refine ⟨h2, h4, ?_⟩
    rw [GluingProfile.const_mul h2 h4, h3, mul_div_cancel₀ _ hl]
  have hPc : ∀ {t}, IsGluedGermAt 𝒟' B.discs (F.surf κ o₀).Z (frozenJ hs o₀) ν lam c' f (g t) → ContinuousAt P t :=
      fun {t} ht => by
    have h1 : ContinuousAt (fun t => ν (g t)) t := ContinuousAt.comp (g := ν) ht.continuousAt hg.continuousAt
    have h2 : ContinuousAt (fun t => lam (g t)) t := ContinuousAt.comp (g := lam) ht.continuousAt_lam hg.continuousAt
    have h3 : ContinuousAt u t := continuousAt_pi.2 fun e => by
      obtain ⟨a1, a2, -⟩ := hval ht e
      refine ContinuousAt.comp (g := κ.mul)
        (f := fun t : LocalPar 𝒟' => (t.2.1 e, lam (g t) e / (twoScale.1 : ℂ) ^ 2))
        (GluingProfile.contDiffAt_mul a1 a2).continuousAt (ContinuousAt.prodMk ?_ ?_)
      · exact ((continuous_apply e).comp (continuous_subtype_val.comp continuous_snd)).continuousAt
      · exact (continuousAt_pi.1 h2 e).div_const _
    exact ContinuousAt.comp (g := fun z : (F.Npar o₀ × F.𝔡.E) × ((F.surf κ o₀).X.nodes → ℂ) => newPar hs o₀ z.1 z.2)
      (f := fun t => (ν (g t), u t)) (contDiff_newPar hs o₀).continuous.continuousAt (h1.prodMk h3)
  have hP0 : P (localBase 𝒟') = o₀.1 := by
    have h1 : u (localBase 𝒟') = 0 := funext fun e => GluingProfile.mul_zero_left _
    change newPar hs o₀ (ν (g (localBase 𝒟'))) (u (localBase 𝒟')) = _
    rw [hν0, h1, newPar_zero]
  -- the good parameters
  let Good : LocalPar 𝒟' → Prop := fun t =>
    IsGluedGermAt 𝒟' B.discs (F.surf κ o₀).Z (frozenJ hs o₀) ν lam c' f (g t) ∧
      (∃ h : P t ∈ F.O, (F.gpar κ ⟨P t, h⟩).2.1 ∈ T.V) ∧
        ∃ h : addPar o₀ (ν (g t)) ∈ F.O, (F.gpar κ ⟨_, h⟩).2.1 ∈ T.V
  have hGood : ∀ᶠ t in 𝓝 (localBase 𝒟'), Good t := by
    have h1 : ∀ᶠ o : F.Param in 𝓝 o₀.1, ∃ h : o ∈ F.O, (F.gpar κ ⟨o, h⟩).2.1 ∈ T.V := by
      have := eventually_gpar_mem hs o₀
      rw [nhds_subtype, eventually_comap] at this
      filter_upwards [this, F.isOpen_O.mem_nhds o₀.2] with o h2 h3
      exact ⟨h3, h2 ⟨o, h3⟩ rfl⟩
    have h2 : ContinuousAt (fun t => ν (g t)) (localBase 𝒟') :=
      ContinuousAt.comp (g := ν) hgerm'.self_of_nhds.continuousAt hg.continuousAt
    refine hgerm'.and (((hPc hgerm'.self_of_nhds).eventually (by rw [hP0]; exact h1)).and
      (h2.eventually (by beta_reduce; rw [hν0]; exact eventually_addPar hs o₀)))
  have hμ : ∀ {t}, Good t → (μ t).1 = P t ∧ (F.gpar κ (μ t)).2.1 ∈ T.V := fun {t} ht => by
    obtain ⟨h, h'⟩ := ht.2.1
    have e : μ t = ⟨P t, h⟩ := dif_pos h
    rw [e]; exact ⟨rfl, h'⟩
  have hpar : ∀ {t}, Good t → c' (g t) = B.par (innerPar twoScale (F.c κ (μ t))) := fun {t} ht =>
    Subtype.ext (funext fun e => ((par_newPar hs o₀ (hμ ht).1 e).trans (hval ht.1 e).2.2).symm)
  have hKJ : ∀ {t}, Good t → K T (F.gpar κ (μ t)) = frozenJ hs o₀ (ν (g t)) := fun {t} ht =>
    K_newPar hs o₀ (hμ ht).1 (hμ ht).2 ht.2.2.choose ht.2.2.choose_spec
  let fh : ∀ t : LocalPar 𝒟', 𝒟'.Glued (κ.par t.2) → F.𝒟.Glued (F.c κ (μ t)) := fun t ζ =>
    unfreeze T (F.c κ (μ t)) (relabel B.discs (c' (g t)) (B.par (innerPar twoScale (F.c κ (μ t)))) (f (g t) ζ))
  have hμ0 : μ (localBase 𝒟') = o₀ := Subtype.ext ((hμ hGood.self_of_nhds).1.trans hP0)
  refine ⟨μ, fh, hμ0, fun p hp => ?_, ?_⟩
  · have key : ∀ o : F.O, o = o₀ → unfreeze T (F.c κ o) (B.discs.proj (B.par (innerPar twoScale (F.c κ o)))
        (F.𝒟.proj (F.c κ o₀) p)) = F.𝒟.proj (F.c κ o) p := by
      intro o h
      rw [h]
      exact unfreeze_base T p
    exact (congrArg (unfreeze T _) ((congrArg (relabel B.discs _ _) (hf0 _)).trans
      (relabel_proj (hpar hGood.self_of_nhds) _))).trans (key _ hμ0)
  filter_upwards [hGood.eventually_nhds] with t ht
  have ht0 := ht.self_of_nhds
  have hcc : ∀ᶠ t' in 𝓝 t, c' (g t') = B.par (innerPar twoScale (F.c κ (μ t'))) := ht.mono fun t' h => hpar h
  have hμc : ContinuousAt μ t := Topology.IsInducing.subtypeVal.continuousAt_iff.2
    ((hPc ht0.1).congr (ht.mono fun t' h => (hμ h).1.symm))
  have hcμ : ContinuousAt (fun t => F.c κ (μ t)) t := ContinuousAt.comp (g := F.c κ) (F.continuous_c κ).continuousAt hμc
  have hpc : ContinuousAt (fun t => B.par (innerPar twoScale (F.c κ (μ t)))) t := by
    have h1 : ContinuousAt B.par (innerPar twoScale (F.c κ (μ t))) :=
      (B.smoothPar_par _).continuousAt continuous_subtype_val.continuousAt
    exact ContinuousAt.comp (g := B.par) h1 (ContinuousAt.comp (g := innerPar twoScale) (continuousAt_innerPar (hs (μ t))) hcμ)
  have hc'c : ContinuousAt (fun t => c' (g t)) t := hpc.congr (hcc.mono fun _ h => h.symm)
  have hunf := coreSmoothAt_unfreeze T (hs (μ t)) (hμ ht0).2
  constructor
  · -- the isomorphism
    obtain ⟨h1, φ₁, e1⟩ := ht0.1.iso
    obtain ⟨φ₂, e2⟩ := exists_iso_relabel (hpar ht0) (hKJ ht0).symm h1 (K_agreesOn T (hμ ht0).2)
    obtain ⟨φ₃, e3⟩ := exists_iso_unfreeze T (hs (μ t)) (hμ ht0).2 (F.agreesOn (μ t))
    have e4 : ∀ ζ, ((φ₁.trans φ₂).trans φ₃).φ ζ = fh t ζ := fun ζ =>
      (e3 _).trans (congrArg _ ((e2 _).trans (congrArg _ (e1 ζ))))
    refine ⟨⟨(φ₁.trans φ₂).trans φ₃, fun l => ?_⟩, e4⟩
    change ((φ₁.trans φ₂).trans φ₃).φ '' (𝒟'.proj _ '' (F.𝒟.proj _ '' α.P l)) = F.𝒟.proj _ '' α.P l
    refine (image_image _ _ _).trans ((image_image _ _ _).trans (image_congr fun p hp => ?_))
    have h2 : F.𝒟.proj (F.c κ o₀) p ∈ (F.surf κ o₀).marks := mem_iUnion_of_mem l (mem_image_of_mem _ hp)
    have h3 : ∀ x, F.𝒟.proj (F.c κ o₀) p ∉ 𝒟'.cdisk x 1 := fun x h =>
      disjoint_left.1 hM (SmallDiskStructure.mem_union.2 ⟨x, h⟩) h2
    refine (e4 _).trans ((congrArg (unfreeze T _) ((congrArg (relabel B.discs _ _)
      (ht0.1.fix _ (Or.inl h2) h3)).trans (relabel_proj (hpar ht0) _))).trans ?_)
    exact unfreeze_proj T (hs (μ t)) (hμ ht0).2 fun x h =>
      disjoint_left.1 F.off_marks (SmallDiskStructure.mem_union.2 ⟨x, h⟩) (mem_iUnion_of_mem l hp)
  · exact hμc
  · have h1 := ht0.1.coreContinuousAt.pullback (s := g) hg.continuousAt
    have h2 := (coreSmoothAt_relabel (𝒟 := B.discs) (fun _ : LocalPar 𝒟' => (0 : ℝ)) hc'c hcc).coreContinuousAt
      continuousAt_const
    have h3 := (hunf.coreContinuousAt continuous_subtype_val.continuousAt).pullback (s := fun t => F.c κ (μ t)) hcμ
    exact h3.comp (h2.comp h1)
  · intro W _ _ _ τ w₀ hτ hk hb
    subst hτ
    have hb' : ContDiffAt ℝ ∞ (fun w => (g (τ w)).2.1) w₀ := by
      refine contDiffAt_pi.2 fun e => ?_
      refine (κ.contDiff_const.contDiffAt.comp w₀ (contDiffAt_pi.1 hb e)).congr_of_eventuallyEq
        (Eventually.of_forall fun w => κ.par_val _ e)
    obtain ⟨s1, s2, s3⟩ := ht0.1.smooth W (fun w => g (τ w)) w₀ rfl hk hb'
    have hτc : ContinuousAt τ w₀ := by
      refine ContinuousAt.prodMk ?_ ?_
      · exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 hk.continuousAt
      · exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 hb.continuousAt
    have s4 : ContDiffAt ℝ ∞ (fun w => u (τ w)) w₀ := contDiffAt_pi.2 fun e => by
      obtain ⟨a1, a2, -⟩ := hval ht0.1 e
      exact ContDiffAt.comp w₀ (g := κ.mul)
        (f := fun w => ((τ w).2.1 e, lam (g (τ w)) e / (twoScale.1 : ℂ) ^ 2))
        (GluingProfile.contDiffAt_mul a1 a2) ((contDiffAt_pi.1 hb e).prodMk ((contDiffAt_pi.1 s2 e).div_const _))
    have s5 : ContDiffAt ℝ ∞ (fun w => (μ (τ w)).1) w₀ := by
      refine ContDiffAt.congr_of_eventuallyEq ?_ ((hτc.eventually ht).mono fun w h => (hμ h).1)
      exact ContDiffAt.comp w₀
        (g := fun z : (F.Npar o₀ × F.𝔡.E) × ((F.surf κ o₀).X.nodes → ℂ) => newPar hs o₀ z.1 z.2)
        (f := fun w => (ν (g (τ w)), u (τ w))) (contDiff_newPar hs o₀).contDiffAt (s1.prodMk s4)
    refine ⟨s5, ?_⟩
    have s6 : ContDiffAt ℝ ∞ (fun w => (F.c κ (μ (τ w))).1) w₀ := contDiffAt_pi.2 fun e =>
      (κ.contDiff_const.contDiffAt.comp w₀ (contDiffAt_pi.1 (contDiffAt_fst.comp w₀ s5) e)).congr_of_eventuallyEq
        (Eventually.of_forall fun w => κ.par_val _ e)
    have k2 : CoreSmoothAt B.discs B.discs (id : W → W) (fun w => c' (g (τ w)))
        (fun w => B.par (innerPar twoScale (F.c κ (μ (τ w))))) (fun w => relabel B.discs _ _) w₀ :=
      coreSmoothAt_relabel id (ContinuousAt.comp (g := fun t => c' (g t)) hc'c hτc) (hτc.eventually hcc)
    have k3 : CoreSmoothAt B.discs F.𝒟 (id : W → W) (fun w => B.par (innerPar twoScale (F.c κ (μ (τ w)))))
        (fun w => F.c κ (μ (τ w))) (fun w => unfreeze T (F.c κ (μ (τ w)))) w₀ :=
      (hunf.pullback (s := fun w => F.c κ (μ (τ w)))
        (ContinuousAt.comp (g := fun t => F.c κ (μ t)) hcμ hτc)).mono (θ' := id)
        (τ := fun w => (F.c κ (μ (τ w))).1) s6 (Eventually.of_forall fun _ => rfl)
    exact k3.comp' (k2.comp' s3 continuousAt_id) continuousAt_id

end LocalFamily

end GWMemoir.General
