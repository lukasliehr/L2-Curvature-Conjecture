import Curvature.Bel.VacuumDivergence.Array
import Curvature.Bel.Maxwell

/-!
# A dual-free tensor formula in arbitrary bases

Theorem 19.17 (`sc:bel:vacuum-divergence`). Write the Maxwell expression
as a sum of contractions of two tensors. Its bilinear version also
applies after one of the inputs has been differentiated.
-/

open Module
noncomputable section

namespace Curvature.Bel.VacuumDivergence

open Tensor Tensor.WeightedContractions

abbrev Mat := Matrix Slot Slot ℝ

def paired (H : Mat) (F G : Components) : Components := fun a b c d =>
  ∑ i, ∑ j, ∑ r, ∑ s, H i r * H j s * (F a i c j * G b r d s)

def correct (g H : Mat) (P : Components) : Components := fun a b c d =>
  P a b c d + P a b d c - 1/2 * g a b * ∑ i, ∑ j, H i j * P i j c d

def expression (g H : Mat) (F G : Components) : Components :=
  correct g H (paired H F G)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {L : V ≃ₗ[ℝ] Dual ℝ V} {b : Basis Slot ℝ V} {F : Tensor V 0 4}

def correction (L : V ≃ₗ[ℝ] Dual ℝ V) (P : Tensor V 0 4) : Tensor V 0 4 :=
  P + permute (Equiv.swap (2 : Slot) 3) P -
    (1/2 : ℝ) • product (ofBilinear L.toLinearMap) (tracePair L P)

def bilinear (L : V ≃ₗ[ℝ] Dual ℝ V) (F G : Tensor V 0 4) : Tensor V 0 4 :=
  correction L (cross L F G)

theorem entries_correction (b : Basis Slot ℝ V) (hs : ∀ x y, L x y = L y x)
    (P : Tensor V 0 4) :
    let g := Matrix.of fun i j => L (b i) (b j)
    entries b (correction L P) = correct g g⁻¹ (entries b P) := by
  funext a r c d
  have he (i j k l : Slot) : Fin.append ![i,j] ![k,l] = ![i,j,k,l] := by
    funext u; fin_cases u <;> rfl
  have ht (i j : Slot) : Fin.cons i (Fin.cons j ![c,d]) = ![i,j,c,d] := by
    funext u; fin_cases u <;> rfl
  have h₀ : Fin.append (Fin.elim0 : Fin 0 → Slot) (Fin.elim0 : Fin 0 → Slot) =
      (Fin.elim0 : Fin 0 → Slot) := by funext i; exact Fin.elim0 i
  have hp := product_components b (ofBilinear L.toLinearMap) (tracePair L P)
    Fin.elim0 Fin.elim0 ![a,r] ![c,d]
  rw [h₀,he,tracePair_components L b hs,components_eq_evaluate b (ofBilinear L.toLinearMap),
    ofBilinear_apply] at hp
  have hx : entries b (permute (Equiv.swap 2 3) P) a r c d = entries b P a r d c :=
    entries_permute _ _ _ _ _ _ _
  simp only [entries] at hx
  simp only [entries,correction,map_sub,map_add,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,hx,hp,correct,ht,Matrix.of_apply,mul_assoc]
  rfl

theorem entries_bilinear (b : Basis Slot ℝ V) (hs : ∀ x y, L x y = L y x)
    (F G : Tensor V 0 4) :
    let g := Matrix.of fun i j => L (b i) (b j)
    entries b (bilinear L F G) = expression g g⁻¹ (entries b F) (entries b G) := by
  rw [bilinear,entries_correction b hs]
  dsimp only [expression]
  congr 1
  funext a r c d
  rw [cross_coordinates b hs]
  simp only [paired,Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem bilinear_frame (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (F G : Tensor V 0 4) :
    entries b (bilinear L F G) = correctedFrame (part (entries b F) (entries b G)) := by
  rw [bilinear,entries_correction b (symmetric hb),cross_frame hb]
  funext a r c d
  rw [correct,inverse_gram_eq hb,gram_eq hb,correctedFrame,tr]
  simp [WeylArray.lorentz,Matrix.diagonal_apply,ite_mul]

theorem Q_eq_bilinear (h : IsWeyl L F) (hb : Observer.LorentzFrame L.toLinearMap b 0)
    (o : Orientation ℝ V Slot) : Q L o F = bilinear L F F := by
  refine entries_ext b fun a r c d => ?_
  rw [Q_maxwell h hb o b,bilinear_frame hb]
  dsimp only
  rw [inverse_gram_eq hb]
  have hg (i j : Slot) : L (b i) (b j) = WeylArray.lorentz i j :=
    congrFun (congrFun (gram_eq hb) i) j
  have hs (P : Components) (a r c d : Slot) :
      (∑ j, WeylArray.sign j * ∑ i, WeylArray.sign i * (P a i c j * P r i d j)) =
        part P P a r c d := by
    rw [part,Finset.sum_comm (f := fun i j => WeylArray.sign i * WeylArray.sign j * P r i d j * P a i c j)]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hg,WeylArray.lorentz,Matrix.diagonal_apply,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,correctedFrame,tr,mul_add,mul_sub,Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [hs,hs]
  congr 1
  simp only [Finset.mul_sum]
  conv_lhs => rw [← Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [part]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Curvature.Bel.VacuumDivergence
