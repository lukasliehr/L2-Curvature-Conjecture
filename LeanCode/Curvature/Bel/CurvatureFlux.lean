import Curvature.Bel.VacuumCurrent.Expression
import Curvature.Bel.NullFlux
import Curvature.Bel.Balance.Finiteness

/-!
# Curvature flux on a comparison optical face

Lemma 19.48 (`st:fd021-1:curvature-flux`). Insert the null generator
in the last slot of the curvature. Sum all ordered triples in the
observer frame. Symmetry of the Bel–Robinson tensor then identifies
the pointwise density, including at the terminal slice.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel

namespace Phase

variable {R : Region} (Q : Phase R) {p : ChartPoint}

theorem flux_frame (hp : p ∈ R.O) :
    ∃ b : Basis Slot ℝ ChartPoint, Observer.LorentzFrame (R.flat hp).toLinearMap b 0 ∧
      b 0 = R.T p ∧ Null.outgoing b = Q.L p ∧ b.orientation = Region.basis.orientation := by
  obtain ⟨e,he,ht,_⟩ := R.adapted hp
  obtain ⟨ho,hu⟩ := Q.normal_data hp
  obtain ⟨a,ha,hn,ha'⟩ := adapt_normal he (R.symm hp) (N := Q.N p)
    hu (by rw [ht]; exact ho)
  obtain ⟨b,hb,hb',h,hb₀⟩ := orient_frame ha' Region.basis.orientation
  have H := hb.trans (ha.trans ht)
  refine ⟨b,h,H,?_,hb₀⟩
  rw [Null.outgoing, H,hb',hn,N,add_sub_cancel]

theorem insert_norm_frame (b : Basis Slot ℝ ChartPoint)
    (hb : Observer.LorentzFrame (R.g p).toBilinForm b 0) (ht : b 0 = R.T p) :
    R.insertNormSq Q.L p =
      ∑ i, ∑ j, ∑ k, Tensor.components b 0 3 (insertLast (R.curvature p) (Q.L p))
        (Fin.elim0,![i,j,k]) ^ 2 := by
  have ho : Observer.OrthoFrame (Observer.form (R.g p).toBilinForm (R.T p)) b := by
    rw [← ht]
    exact hb.ortho
  rw [Region.insertNormSq,ho.contract_eq_sq]
  simp only [DivCurl.sum_tuples_succ,Fintype.sum_subsingleton _ Fin.elim0]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply]
  have he : Fin.cons i (Fin.cons j (Fin.cons k (Fin.elim0 : Fin 0 → Slot))) =
      (![i,j,k] : Fin 3 → Slot) := by funext l; fin_cases l <;> rfl
  rw [he]
  rfl

theorem curvature_flux_point (hp : p ∈ R.O) :
    R.insertNormSq Q.L p = 4 * R.P p (Q.L p) := by
  obtain ⟨b,hb,ht,hl,ho⟩ := Q.flux_frame hp
  rw [Q.insert_norm_frame b hb ht, ← hl, Null.contracted_eq,
    Null.contraction_flux (R.curvature_weyl hp) hb ho, Null.density, ht,
    ← R.bel_eq hp, R.P_apply]
  rw [(R.bel_pairs hp).exchange (Null.outgoing b),
    (R.bel_pairs hp).second (R.T p) (R.T p) (Null.outgoing b)]

theorem curvature_flux (v : ℝ) {D : Set ChartPoint} (hk : IsCompact D) (hs : D ⊆ R.omega) :
    IntegrableOn (fun p => R.P p (Q.L p)) (D ∩ Q.level v) (Q.measure v) ∧
    IntegrableOn (R.insertNormSq Q.L) (D ∩ Q.level v) (Q.measure v) ∧
    (∫ p in D ∩ Q.level v, R.P p (Q.L p) ∂Q.measure v) =
      1/4 * ∫ p in D ∩ Q.level v, R.insertNormSq Q.L p ∂Q.measure v := by
  have hc := Q.compact_level v hk (hs.trans R.toShape.omega_subset)
  have hi := Q.optical_integrable R.smooth_P v hc inter_subset_right
  have he : R.insertNormSq Q.L =ᵐ[(Q.measure v).restrict (D ∩ Q.level v)]
      fun p => 4 * R.P p (Q.L p) :=
    (ae_restrict_mem hc.measurableSet).mono fun _ h => Q.curvature_flux_point h.2.1
  refine ⟨hi,(hi.const_mul 4).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul]
  ring

end Phase
end Curvature.Bel
