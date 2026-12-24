import SFT.Building.FamilyPull
import GWMemoir.General.CoreSmoothGermsClosed

/-!
# Families of disconnected noded surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §2.4 and Section 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1.
The noded surfaces which occur as domains of buildings are finite disjoint unions of surfaces `α c`, and the uniformizing families are products: for
`o = (a_c, v_c)_c` the member is the disjoint union of the surfaces `(S_c, j_c(v_c))` glued with the parameters `a_c`.

Let `T` be a `FamilySystem`, that is, a choice of uniformizing families of the `α c`, which is equal for isomorphic `α c`.

* `ParamSystem.Par T`, `ParamSystem.member T o`: the parameters `o = (a, v)` and the member of the family; it is the glued surface
  `MultiDisks.glued` (`ParamSystem.multi_member`). `ParamSystem.isoZero`: the member of `o = 0` is `α`.
* **`ParamSystem.mulAction`**: the action of the automorphism group of `(α c)_c` on the parameters. An automorphism may interchange the pieces and the marked points
  with the same label; `ParamSystem.smul_eq` describes it on the pieces, and it is a linear map (`ParamSystem.contDiff_smul`).
* **`ParamSystem.canon`**: the canonical isomorphisms `g_o : α_o → α_{g ∗ o}`, `[p] ↦ [g(p)]`; they are smooth families, see `ParamSystem.smoothIsoAt_canon`.
* **`FamilySystem.exists_eq_canon`**: every isomorphism between members of the family is one of these. `ParamSystem.eq_of_eqOn_core`: an automorphism is
  determined by its values off the discs.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

variable {L : Type} {I : Type} [Finite I] {α : I → MarkedSurface L} {S : GluingSystem α}

namespace ParamSystem

variable (T : ParamSystem S)

/-! ## 1. Isomorphisms between two factors -/

section Factor

variable {T} {c c' : I} (θ : MarkedSurface.Iso (α c) (α c')) {o : (T.F c).O} {o' : (T.F c').O}

theorem c_eq (h : o'.1 = S.act θ o.1) : (T.F c').c .exponential o' = ((T.F c).c .exponential o).map (S.mapsDisks θ) := by
  have h1 : (T.F c').a o' = ((T.F c).a o).map (S.mapsDisks θ) := Subtype.ext (congrArg Prod.fst h)
  change GluingProfile.exponential.par ((T.F c').a o') = _
  rw [h1]; exact GluingProfile.exponential.par_map (S.mapsDisks θ) _

theorem transports (h : o'.1 = S.act θ o.1) :
    Transports θ.1 (S.G c).𝒟 (S.G c').𝒟 ((T.F c).c .exponential o) ((T.F c').c .exponential o') := by
  rw [c_eq θ h]; exact transports_map _ _

/-- **The canonical isomorphism** `α_{c,o} → α_{c',θ ∗ o}` of an isomorphism `θ : α c → α c'`. -/
def canonTo (h : o'.1 = S.act θ o.1) : MarkedSurface.Iso ((T.F c).surf .exponential o) ((T.F c').surf .exponential o') :=
  MarkedSurface.glueIsoOf θ (S.mapsDisks θ) (transports θ h) (by
    have h1 := S.symmetric θ _ ((T.F c).v_mem o)
    rwa [show S.τ θ o.1.2 = o'.1.2 from (congrArg Prod.snd h).symm] at h1) ((T.F c).marks_dom .exponential o)

theorem canonTo_proj (h : o'.1 = S.act θ o.1) {p : (α c).X.S} (hp : p ∈ (S.G c).𝒟.dom ((T.F c).c .exponential o)) :
    (canonTo θ h).φ ((S.G c).𝒟.proj ((T.F c).c .exponential o) p) = (S.G c').𝒟.proj ((T.F c').c .exponential o') (θ.φ p) :=
  MarkedSurface.glueIsoOf_proj _ _ _ _ _ hp

theorem mem_dom_iff (h : o'.1 = S.act θ o.1) (p : (α c).X.S) :
    θ.φ p ∈ (S.G c').𝒟.dom ((T.F c').c .exponential o') ↔ p ∈ (S.G c).𝒟.dom ((T.F c).c .exponential o) :=
  (transports θ h).mem_dom_iff (S.mapsDisks θ) p

end Factor

/-! ## 2. The family -/

/-- **The parameters** `o = (a_c, v_c)_c`. -/
abbrev Par : Type := ∀ c, (T.F c).O

/-- The gluing parameters. -/
def plumb (o : T.Par) : MultiPar fun c => (α c).X := fun c => (T.F c).c .exponential (o c)

/-- **The member of the family** with the parameter `o`, as a family of marked surfaces. -/
def member (o : T.Par) (c : I) : MarkedSurface L := (T.F c).surf .exponential (o c)

/-- The discs. -/
def discs (_ : ParamSystem S) : MultiDisks fun c => (α c).X := fun c => (S.G c).𝒟

theorem agrees (o : T.Par) (c : I) : (T.discs c).AgreesOn ((S.G c).𝔡.j (o c).1.2) := (T.F c).agreesOn (o c)

/-- The disjoint union of the pieces is the glued surface of `MultiGlue.lean`. -/
theorem multi_member (o : T.Par) : multi (T.member o) = T.discs.glued (T.plumb o) (T.agrees o) := rfl

/-- The projection of the surface without the discs `|z_x| ≤ |c_x|` to the glued surface. -/
def pr (o : T.Par) (c : I) (p : (α c).X.S) : (multi (T.member o)).S := ⟨c, (S.G c).𝒟.proj (T.plumb o c) p⟩

theorem multiMarks_member (o : T.Par) (l : L) : multiMarks (T.member o) l = T.discs.proj (T.plumb o) (T.agrees o) '' multiMarks α l := by
  ext z
  obtain ⟨c, z⟩ := z
  constructor
  · rintro ⟨p, hp, h⟩; exact ⟨⟨c, p⟩, hp, congrArg (Sigma.mk c) h⟩
  · rintro ⟨⟨c', p⟩, hp, h⟩
    obtain rfl : c' = c := congrArg Sigma.fst h
    exact ⟨p, hp, sigma_mk_injective (β := fun c => (S.G c).𝒟.Glued (T.plumb o c)) h⟩

/-- The marked points are not removed by the gluing. -/
theorem marks_dom (o : T.Par) (c : I) : (α c).marks ⊆ (S.G c).𝒟.dom (T.plumb o c) := (T.F c).marks_dom .exponential (o c)

theorem exists_rep (o : T.Par) (c : I) (ζ : (T.member o c).X.S) : ∃ p ∈ (S.G c).𝒟.dom (T.plumb o c), (S.G c).𝒟.proj (T.plumb o c) p = ζ :=
  GluingRel.exists_rep (G := (S.G c).𝒟.plumb (T.plumb o c)) ζ

/-- **The member of `o = 0` is `(α c)_c`.** -/
def isoZero : MultiIso α (T.member 0) := .ofPieces (Equiv.refl I) fun c => (T.F c).isoZero .exponential

theorem isoZero_app (c : I) (p : (α c).X.S) : T.isoZero.app c p = T.pr 0 c p := rfl

/-! ## 3. The action of the automorphism group -/

section Action

variable {T} (g : MultiAut α)

theorem perm_symm (c' : I) : g.perm (g.perm.symm c') = c' := g.perm.apply_symm_apply c'

/-- **The action `(g ∗ o)_{f(c)} = (g_c ∗ a_c, τ(g_c) v_c)`** of an automorphism with the bijection `f` and the pieces `g_c : α c → α (f c)`. -/
def smulPar (o : T.Par) : T.Par := fun c' => ⟨S.act (g.pieceTo (perm_symm g c')) (o (g.perm.symm c')).1, T.mem_O _ _ (o _).2⟩

/-- **The action on the pieces.** -/
theorem smulPar_eq (o : T.Par) {c c' : I} (h : g.perm c = c') : (smulPar g o c').1 = S.act (g.pieceTo h) (o c).1 := by
  have h1 : g.perm.symm c' = c := by rw [← h, Equiv.symm_apply_apply]
  have key : ∀ (d : I) (h2 : g.perm d = c') (_ : d = c), S.act (g.pieceTo h2) (o d).1 = S.act (g.pieceTo h) (o c).1 := by
    rintro d _ rfl; rfl
  exact key _ (perm_symm g c') h1

/-- **The action of the automorphism group on the parameters.** -/
instance mulAction : MulAction (MultiAut α) T.Par where
  smul g o := smulPar g o
  one_smul o := funext fun c => Subtype.ext (by
    have h1 : MultiIso.perm (1 : MultiAut α) c = c := MultiIso.perm_refl c
    refine (smulPar_eq (1 : MultiAut α) o h1).trans ?_
    rw [show MultiIso.pieceTo (1 : MultiAut α) h1 = MarkedSurface.Iso.refl (α c) from MultiIso.pieceTo_refl h1]
    exact S.act_refl _)
  mul_smul f g o := funext fun c'' => Subtype.ext (by
    obtain ⟨c', h2⟩ := f.perm.surjective c''
    obtain ⟨c, h1⟩ := g.perm.surjective c'
    have h3 : MultiIso.perm (f * g) c = c'' := (MultiIso.perm_trans g f c).trans (by rw [h1, h2])
    refine (smulPar_eq (f * g) o h3).trans (Eq.trans ?_ (smulPar_eq f (smulPar g o) h2).symm)
    rw [smulPar_eq g o h1, show MultiIso.pieceTo (f * g) h3 = (g.pieceTo h1).trans (f.pieceTo h2) from MultiIso.pieceTo_trans g f h1 h2 h3]
    exact S.act_trans _ _ _)

theorem smul_eq (o : T.Par) {c c' : I} (h : g.perm c = c') : ((g • o) c').1 = S.act (g.pieceTo h) (o c).1 := smulPar_eq g o h

/-- The same with an isomorphism `θ : α c → α c'` which is given by `g`. -/
theorem smul_eq_of_app (o : T.Par) {c c' : I} {θ : MarkedSurface.Iso (α c) (α c')} (h : ∀ x, g.app c x = ⟨c', θ.φ x⟩) :
    ((g • o) c').1 = S.act θ (o c).1 := by
  obtain ⟨x⟩ := nonempty_piece (α c).X
  have h1 : g.perm c = c' := g.perm_eq (h x)
  rw [smul_eq g o h1, g.eq_pieceTo h1 h]

theorem smul_zero_par : g • (0 : T.Par) = 0 := funext fun c' => Subtype.ext (by
  obtain ⟨c, h⟩ := g.perm.surjective c'
  exact (smul_eq g 0 h).trans (S.act_zero _))

theorem continuous_smul_par : Continuous fun o : T.Par => g • o := continuous_pi fun c' => by
  obtain ⟨c, h⟩ := g.perm.surjective c'
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
  change Continuous fun o : T.Par => ((g • o) c').1
  rw [show (fun o : T.Par => ((g • o) c').1) = fun o => S.act (g.pieceTo h) (o c).1 from funext fun o => smul_eq g o h]
  have h1 : Continuous fun o : (T.F c).O => (o.1 : (T.F c).Param) := continuous_subtype_val
  have h2 : Continuous fun o : T.Par => o c := by fun_prop
  exact (S.contDiff_act (g.pieceTo h)).continuous.comp (h1.comp h2)

/-- **The canonical isomorphism** `g_o : α_o → α_{g ∗ o}`. -/
def canon (o : T.Par) : MultiIso (T.member o) (T.member (g • o)) := .ofPieces g.perm fun _ => canonTo (g.pieceTo rfl) (smul_eq g o rfl)

/-- The canonical isomorphism on the pieces. -/
theorem canon_app (o : T.Par) (c : I) (ζ : (T.member o c).X.S) :
    (canon g o).app c ζ = ⟨g.perm c, (canonTo (T := T) (g.pieceTo rfl) (smul_eq g o rfl)).φ ζ⟩ := rfl

/-- `g_o[p] = [g(p)]`. -/
theorem canon_pr (o : T.Par) {c c' : I} {p q : (α _).X.S} (hp : p ∈ (S.G c).𝒟.dom (T.plumb o c)) (h : g.app c p = ⟨c', q⟩) :
    (canon g o).1.φ (T.pr o c p) = T.pr (g • o) c' q := by
  obtain rfl : g.perm c = c' := g.perm_eq h
  have h1 : (g.pieceTo rfl).φ p = q := sigma_mk_injective (β := fun c => (α c).X.S) ((g.app_eq_pieceTo rfl p).symm.trans h)
  refine congrArg (Sigma.mk (g.perm c)) ((canonTo_proj (T := T) (g.pieceTo rfl) (smul_eq g o rfl) hp).trans ?_)
  rw [h1]; rfl

end Action

/-! ## 4. Smooth dependence -/

section Smooth

variable {T} (g : MultiAut α)

/-- The action is linear and smooth. -/
theorem contDiff_smul [Fintype I] : ∃ A : (∀ c, (S.G c).Param) → ∀ c, (S.G c).Param, ContDiff ℝ ∞ A ∧ ∀ (o : T.Par) c, ((g • o) c).1 = A (fun d => (o d).1) c :=
  ⟨fun w c' => S.act (g.pieceTo (perm_symm g c')) (w (g.perm.symm c')), contDiff_pi.2 fun _ => (S.contDiff_act _).comp (contDiff_pi.1 contDiff_id _), fun _ _ => rfl⟩

variable {Z : Type*} [TopologicalSpace Z] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The canonical isomorphisms are smooth families**, on every piece, if the parameters are smooth functions of `ϑ`. -/
theorem smoothIsoAt_canon {ϑ : Z → W} {z₀ : Z} (o : Z → T.Par) (hϑ : ContinuousAt ϑ z₀) (c : I)
    (ho : SmoothGluingAt ϑ (fun z => (T.F c).a (o z c)) z₀) :
    SmoothIsoAt (S.G c).𝒟 (S.G (g.perm c)).𝒟 ϑ (fun z => (T.F c).a (o z c)) (fun z => (T.F (g.perm c)).a ((g • o z) (g.perm c)))
      (fun z => (canonTo (T := T) (g.pieceTo rfl) (smul_eq g (o z) rfl)).φ) (fun z => (canonTo (T := T) (g.pieceTo rfl) (smul_eq g (o z) rfl)).symm.φ) z₀ :=
  smoothIsoAt_of_transports (S.mapsDisks (g.pieceTo rfl)) hϑ ho (fun z => congrArg Prod.fst (smul_eq g (o z) rfl))
    (fun z => transports (T := T) _ (smul_eq g (o z) rfl)) (fun z _ hp => canonTo_proj (T := T) _ (smul_eq g (o z) rfl) hp)
    fun z ζ => (canonTo (T := T) (g.pieceTo rfl) (smul_eq g (o z) rfl)).symm_apply_apply ζ

end Smooth

/-! ## 5. Automorphisms are determined on the core -/

/-- **An automorphism is determined by its values off the discs.** -/
theorem eq_of_eqOn_core {g h : MultiAut α} (H : ∀ c, ∀ p ∉ (S.G c).𝒟.union, g.app c p = h.app c p) : g = h := by
  have key : ∀ g : MultiAut α, (∀ c, ∀ p ∉ (S.G c).𝒟.union, g.app c p = ⟨c, p⟩) → g = 1 := fun g hg => MultiIso.ext fun c x => by
    have hne : ∃ p, p ∉ (S.G c).𝒟.union := by
      by_contra hcon
      push Not at hcon
      obtain ⟨y⟩ := nonempty_piece (α c).X
      obtain ⟨x, -⟩ := SmallDiskStructure.mem_union.1 (hcon y)
      have h1 := pt_one_mem_closure (S.G c).𝒟 x
      rw [show ((S.G c).𝒟.union)ᶜ = ∅ from compl_empty_iff.2 (eq_univ_of_forall hcon), closure_empty] at h1
      exact h1
    obtain ⟨p₀, hp₀⟩ := hne
    have h1 : g.perm c = c := g.perm_eq (hg c p₀ hp₀)
    have h2 : ∀ p ∉ (S.G c).𝒟.union, (g.pieceTo h1).φ p = p := fun p hp =>
      sigma_mk_injective (β := fun c => (α c).X.S) ((g.app_eq_pieceTo h1 p).symm.trans (hg c p hp))
    exact (g.app_eq_pieceTo h1 x).trans (congrArg (Sigma.mk c) (aut_eq_one (S.G c).𝒟 (g.pieceTo h1).1 (S.mapsDisks _) h2 x))
  have h1 : h⁻¹ * g = 1 := key _ fun c p hp => by
    refine (congrArg h.1.symm.φ (H c p hp)).trans ?_
    exact h.1.symm_φ_apply ⟨c, p⟩
  exact (inv_mul_eq_one.1 h1).symm

end ParamSystem

/-! ## 6. Every isomorphism is canonical -/

namespace FamilySystem

open ParamSystem

variable (T : FamilySystem S)

/-- **Every isomorphism between members of the family is a canonical isomorphism** `g_o`, for an automorphism `g` with `o' = g ∗ o`. -/
theorem exists_eq_canon {o o' : T.Par} (ψ : MultiIso (T.member o) (T.member o')) : ∃ g : MultiAut α, o' = g • o ∧
    ∀ c, ∀ p ∈ (S.G c).𝒟.dom (T.plumb o c), ∀ c' q, g.app c p = ⟨c', q⟩ → ψ.1.φ (T.pr o c p) = T.pr o' c' q := by
  have h1 : ∀ c, ∃ θ : MarkedSurface.Iso (α c) (α (ψ.perm c)), (o' (ψ.perm c)).1 = S.act θ (o c).1 ∧
      ∀ p ∈ (S.G c).𝒟.dom (T.plumb o c), (ψ.piece c).φ ((S.G c).𝒟.proj (T.plumb o c) p) = (S.G (ψ.perm c)).𝒟.proj (T.plumb o' (ψ.perm c)) (θ.φ p) := fun c => by
    obtain ⟨θ⟩ := T.separated (o c) (o' (ψ.perm c)) ⟨ψ.piece c⟩
    let o₁ : (T.F (ψ.perm c)).O := ⟨S.act θ (o c).1, T.mem_O θ _ (o c).2⟩
    let χ := canonTo (T := T.toParamSystem) (o := o c) (o' := o₁) θ rfl
    obtain ⟨g, h2, h3⟩ := (T.isUniformizing (ψ.perm c)).iso o₁ (o' (ψ.perm c)) (χ.symm.trans (ψ.piece c))
    refine ⟨θ.trans (MarkedSurface.autIso g), ?_, fun p hp => ?_⟩
    · exact (congrArg Subtype.val h2).trans ((S.act_trans θ (MarkedSurface.autIso g) (o c).1).trans (S.act_aut g _)).symm
    · have h4 := canonTo_proj (T := T.toParamSystem) (o := o c) (o' := o₁) θ rfl hp
      have h5 := h3 (θ.φ p) ((mem_dom_iff (T := T.toParamSystem) (o := o c) (o' := o₁) θ rfl p).2 hp)
      refine Eq.trans ?_ h5
      exact congrArg (ψ.piece c).φ ((χ.symm_apply_apply _).symm.trans (congrArg χ.symm.φ h4))
  choose θ h2 h3 using h1
  let g : MultiAut α := .ofPieces ψ.perm θ
  refine ⟨g, funext fun c' => ?_, fun c p hp c' q h => ?_⟩
  · obtain ⟨c, rfl⟩ := ψ.perm.surjective c'
    exact Subtype.ext ((h2 c).trans (smul_eq_of_app g o (θ := θ c) fun x => rfl).symm)
  · obtain rfl : ψ.perm c = c' := congrArg Sigma.fst h
    have h4 : (θ c).φ p = q := sigma_mk_injective (β := fun c => (α c).X.S) h
    refine (ψ.app_eq c _).trans (congrArg (Sigma.mk (ψ.perm c)) ((h3 c p hp).trans ?_))
    rw [h4]

/-- **Isomorphic members** have parameters in one orbit of the group. -/
theorem nonempty_iso_iff {o o' : T.Par} : Nonempty (MultiIso (T.member o) (T.member o')) ↔ ∃ g : MultiAut α, o' = g • o :=
  ⟨fun ⟨ψ⟩ => let ⟨g, h, _⟩ := T.exists_eq_canon ψ; ⟨g, h⟩, fun ⟨g, h⟩ => h ▸ ⟨canon g o⟩⟩

end FamilySystem

end SFT
