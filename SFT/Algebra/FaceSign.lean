import SFT.Algebra.BoundaryAlgebra

/-!
# The sign of a face for ends of any parity

`PMatch.wsign_eq_ksign` compares the sign of a matching in the Weyl algebra with the sign at a boundary point, if the curves on both floors have odd index. With marked points and closed forms the index can be even. Here is the comparison for all parities: with the factor `(-1)^{|N| |P| + |N|}` for each of the two curves, the two signs differ by `(-1)^{(|P_v|+|N_v|) (|P_u|+|N_u|)}` and by a factor which depends only on the free ends (**`PMatch.wsign_ksign`**).
-/

set_option autoImplicit false
set_option linter.style.longLine false

noncomputable section

namespace SFT.Weyl

open Function

variable {O L : Type*} {V : Vars O} {ℓ : L → O}

/-- The two signs of a matching, for words of any parity. -/
theorem wickExp_faceExp {Nv Pv Nu Pu : List L} (hn : (Nv ++ Pv ++ Nu ++ Pu).Nodup) {r : List (L × L)} (h : IsMatching ℓ Pv Nu r) :
    wickExp V ℓ Nv Pv Nu Pu r + (wpar (lpar V ℓ) Nv * wpar (lpar V ℓ) Pv + wpar (lpar V ℓ) Nv) + (wpar (lpar V ℓ) Nu * wpar (lpar V ℓ) Pu + wpar (lpar V ℓ) Nu) =
      faceExp V ℓ Nv Pv Nu Pu r + (wpar (lpar V ℓ) Pv + wpar (lpar V ℓ) Nv) * (wpar (lpar V ℓ) Pu + wpar (lpar V ℓ) Nu) +
        (wpar (lpar V ℓ) (freeOf Nu (r.map Prod.snd) ++ Nv) * wpar (lpar V ℓ) (Pu ++ freeOf Pv (r.map Prod.fst)) + wpar (lpar V ℓ) (freeOf Nu (r.map Prod.snd) ++ Nv)) := by
  classical
  obtain ⟨ρ, hρ⟩ := exists_rank (Nv ++ Pv ++ Nu ++ Pu)
  have hF := wpar_pairWord V h.letter
  have hFs := pairWord_subset h
  have hRs := freeOf_subset Nu (r.map Prod.snd)
  have hSs := freeOf_subset Pv (r.map Prod.fst)
  have hsub : (Pv ++ Nu).Sublist (Nv ++ Pv ++ Nu ++ Pu) := by
    simp only [List.append_assoc]; exact (((List.sublist_append_left Nu Pu).append_left Pv)).trans (List.sublist_append_right _ _)
  have hn1 : (Pv ++ Nu).Nodup := hn.sublist hsub
  obtain ⟨hPn, hNn, hPN⟩ := List.nodup_append.1 hn1
  have hp := h.perm hn1
  have hswap := pairWord_swap_perm r
  have hFF := invs_pairWord_swap (V := V) ρ h.letter fun z hz => ne_of_rank hρ (fun x hx => hsub.subset (List.mem_append_left _ hx))
    (fun x hx => hsub.subset (List.mem_append_right _ hx)) (List.disjoint_of_nodup_append hn1) z.1 (h.fst_subset (List.mem_map_of_mem hz)) z.2 (h.mem z hz)
  have wS := wpar_perm (lpar V ℓ) (freeOf_perm hPn (h.fst.nodup hPn) h.fst_subset)
  have wR := wpar_perm (lpar V ℓ) (freeOf_perm hNn h.snd h.snd_subset)
  have wz : wpar (lpar V ℓ) (r.map Prod.snd) = wpar (lpar V ℓ) (r.map Prod.fst) := by
    unfold wpar
    rw [List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun z hz => by simp only [Function.comp, lpar, h.letter z hz])
  rw [wpar_append] at wS wR
  rw [wz] at wR
  unfold wickExp faceExp
  set F := pairWord r
  set F' := pairWord (r.map Prod.swap)
  set R := freeOf Nu (r.map Prod.snd)
  set S := freeOf Pv (r.map Prod.fst)
  have hperm : (Nv ++ Pv ++ Nu ++ Pu).Perm (F ++ R ++ Nv ++ Pu ++ S) := by
    have h1 := (hp.symm.append_left Nv).append_right Pu
    rw [← Multiset.coe_eq_coe] at h1 ⊢
    simp only [← Multiset.coe_add] at h1 ⊢
    rw [show (Nv : Multiset L) + Pv + Nu + Pu = Nv + (Pv + Nu) + Pu by abel, h1]; abel
  have hsrc : (Nv ++ Pv ++ Nu ++ Pu).Perm (Pu ++ Nu ++ Pv ++ Nv) := by
    rw [← Multiset.coe_eq_coe]; simp only [← Multiset.coe_add]; abel
  have hdst : (F ++ R ++ Nv ++ Pu ++ S).Perm (F' ++ Pu ++ S ++ R ++ Nv) := by
    have h1 := hswap
    rw [← Multiset.coe_eq_coe] at h1 ⊢
    simp only [← Multiset.coe_add] at h1 ⊢
    rw [h1]; abel
  have a0 : Nv ⊆ Nv ++ Pv ++ Nu ++ Pu := fun x hx => by simp [hx]
  have a1 : Pv ⊆ Nv ++ Pv ++ Nu ++ Pu := fun x hx => by simp [hx]
  have a2 : Nu ⊆ Nv ++ Pv ++ Nu ++ Pu := fun x hx => by simp [hx]
  have a3 : Pu ⊆ Nv ++ Pv ++ Nu ++ Pu := fun x hx => by simp [hx]
  obtain ⟨hn3, -, g3⟩ := List.nodup_append.1 hn
  obtain ⟨hn2, -, g2⟩ := List.nodup_append.1 hn3
  obtain ⟨-, -, g1⟩ := List.nodup_append.1 hn2
  have dj : ∀ {X Y : List L}, (∀ x ∈ X, ∀ y ∈ Y, x ≠ y) → List.Disjoint X Y := fun h x hx hy => h x hx x hy rfl
  have dNP : List.Disjoint Nv Pv := dj g1
  have dNN : List.Disjoint Nv Nu := dj fun x hx => g2 x (by simp [hx])
  have dPN : List.Disjoint Pv Nu := dj fun x hx => g2 x (by simp [hx])
  have dNU : List.Disjoint Nv Pu := dj fun x hx => g3 x (by simp [hx])
  have dPU : List.Disjoint Pv Pu := dj fun x hx => g3 x (by simp [hx])
  have dUU : List.Disjoint Nu Pu := dj fun x hx => g3 x (by simp [hx])
  have k1 := cross_swap (lpar V ℓ) ρ Nv Pv (ne_of_rank hρ a0 a1 dNP)
  have k2 := cross_swap (lpar V ℓ) ρ Nv Nu (ne_of_rank hρ a0 a2 dNN)
  have k3 := cross_swap (lpar V ℓ) ρ Nv Pu (ne_of_rank hρ a0 a3 dNU)
  have k4 := cross_swap (lpar V ℓ) ρ Pv Nu (ne_of_rank hρ a1 a2 dPN)
  have k5 := cross_swap (lpar V ℓ) ρ Pv Pu (ne_of_rank hρ a1 a3 dPU)
  have k6 := cross_swap (lpar V ℓ) ρ Nu Pu (ne_of_rank hρ a2 a3 dUU)
  have k7 := cross_swap (lpar V ℓ) ρ R Pu (ne_of_rank hρ (fun x hx => a2 (hRs hx)) a3 fun x hx hy => dUU (hRs hx) hy)
  have k8 := cross_swap (lpar V ℓ) ρ R S (ne_of_rank hρ (fun x hx => a2 (hRs hx)) (fun x hx => a1 (hSs hx)) fun x hx hy => dPN (hSs hy) (hRs hx))
  have k9 := cross_swap (lpar V ℓ) ρ Nv S (ne_of_rank hρ a0 (fun x hx => a1 (hSs hx)) fun x hx hy => dNP hx (hSs hy))
  have cF : ∀ X, cross (lpar V ℓ) ρ F' X = cross (lpar V ℓ) ρ F X := fun X => cross_perm _ _ hswap (List.Perm.refl _)
  rw [koszulExp_eq _ ρ hperm hn hρ, koszulExp_eq _ ρ (hsrc.symm.trans (hperm.trans hdst)) (hsrc.nodup_iff.1 hn) fun x hx y hy =>
    hρ x (hsrc.symm.subset hx) y (hsrc.symm.subset hy)]
  simp only [invs_append, cross_append_left, cF]
  rw [wpar_append, wpar_append]
  -- the parities of the blocks
  have key : ∀ n p m u z R S : ZMod 2, z + S = p → z + R = m →
      (n * p + n * m + n * u + p * m + p * u + m * u) + z + (R * u + R * S + n * u + n * S) + (n * p + n) + (m * u + m) =
        (p + n) * (u + m) + ((R + n) * (u + S) + (R + n)) := by decide
  have key' := key (wpar (lpar V ℓ) Nv) _ _ (wpar (lpar V ℓ) Pu) _ _ _ wS wR
  linear_combination (norm := (ring_nf; reduce_mod_char)) key' + k1 + k2 + k3 + k4 + k5 + k6 + k7 + k8 + k3 + k9 + hFF

/-- **The sign in the Weyl algebra and the sign at a boundary point, for ends of any parity.** -/
theorem PMatch.wsign_ksign {Nv Pv Nu Pu : List O} (M : PMatch Pv Nu) :
    χ (parity V Nv * parity V Pv + parity V Nv) * χ (parity V Nu * parity V Pu + parity V Nu) * M.wsign Nv Pu V =
      χ ((parity V Pv + parity V Nv) * (parity V Pu + parity V Nu)) *
        χ (parity V (M.restN ++ Nv) * parity V (Pu ++ M.restP) + parity V (M.restN ++ Nv)) * M.ksign Nv Pu V := by
  have p1 : wpar (lpar V (posL Nv Pv Nu Pu)) (lNv Nv Pv Nu Pu) = parity V Nv := (wpar_pos _ _).trans (congrArg (parity V) (List.map_get_finRange Nv))
  have p2 : wpar (lpar V (posL Nv Pv Nu Pu)) (lPv Nv Pv Nu Pu) = parity V Pv := (wpar_pos _ _).trans (congrArg (parity V) (List.map_get_finRange Pv))
  have p3 : wpar (lpar V (posL Nv Pv Nu Pu)) (lNu Nv Pv Nu Pu) = parity V Nu := (wpar_pos _ _).trans (congrArg (parity V) (List.map_get_finRange Nu))
  have p4 : wpar (lpar V (posL Nv Pv Nu Pu)) (lPu Nv Pv Nu Pu) = parity V Pu := (wpar_pos _ _).trans (congrArg (parity V) (List.map_get_finRange Pu))
  have p5 : wpar (lpar V (posL Nv Pv Nu Pu)) (M.freeN.map fun j => Sum.inr (Sum.inl j)) = parity V M.restN := wpar_pos _ _
  have p6 : wpar (lpar V (posL Nv Pv Nu Pu)) (M.freeP.map fun i => Sum.inl (Sum.inr i)) = parity V M.restP := wpar_pos _ _
  have h := wickExp_faceExp (V := V) (nodup_labels Nv Pv Nu Pu) (M.isMatching (Nv := Nv) (Pu := Pu))
  rw [M.freeOf_lNu, M.freeOf_lPv, wpar_append, wpar_append, p1, p2, p3, p4, p5, p6] at h
  rw [M.wsign_eq, M.ksign_eq, Pieces.parity_append, Pieces.parity_append]
  simp only [← χ_add]
  congr 1
  linear_combination h

end SFT.Weyl
