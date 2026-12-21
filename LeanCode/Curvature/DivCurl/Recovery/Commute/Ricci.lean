import Curvature.DivCurl.Recovery.Commute.Exchange
import Curvature.Introduction.Size.Ricci

/-!
# Taking the Ricci trace at every order

In the last paragraph of `st:a21-intrinsic-recovery:bounds`, Ricci is
the first-third contraction of curvature. Pair symmetry implements it
by the first slot of the mixed tensor, whose remaining lower slots
are ordered as the acted-on vector and the two curvature directions.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.Recovery.Commute
open Tensor
open Harmonic (X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold 𝓘(ℝ, X) ∞ M]
    {g : BilinearField 𝓘(ℝ, X) M} (hg : IsRiemannian 𝓘(ℝ, X) g) {p : M}

private def traced (p : M) := contract (0 : Fin 1) (1 : Fin 3) (hg.mixedTensor p)

private theorem traced_entry (x : Based M) (l b : Spatial) :
    entry (traced hg) Fin.elim0 ![l,b] x =
      ∑ i, ∑ k, inv hg i k x * entry (hg.jetTensor 0) Fin.elim0 ![k,l,i,b] x := by
  rw [entry,traced,contract_components]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : Fin.insertNth (α := fun _ => Spatial) (1 : Fin 3) i ![l,b] = ![l,i,b] := by
    funext j
    fin_cases j <;> rfl
  rw [hi,components_eq_evaluate, hg.mixedTensor_apply]
  exact mixed_entry hg x i b i l

private theorem traced_eq : hg.ricciJetTensor 0 = traced hg := by
  funext p
  letI := tangent_finite 𝓘(ℝ, X) p
  obtain ⟨e⟩ := frame_nonempty hg (by simp [Harmonic.X]) p
  apply (components e.val 0 2).injective
  funext ⟨I,J⟩
  rw [show I = Fin.elim0 from Subsingleton.elim _ _, show J = ![J 0,J 1] by
    funext k; fin_cases k <;> rfl]
  have he := traced_entry hg ⟨p,e.val⟩ (J 0) (J 1)
  simp only [inv_frame,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq] at he
  refine Eq.trans ?_ he.symm
  rw [components_eq_evaluate,← covariant_apply,SmoothMetric.ricciJetTensor,
    LinearEquiv.apply_symm_apply]
  have hv : e.val ∘ ![J 0,J 1] = ![e.val (J 0),e.val (J 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  have ht := (hg.signed_traces (p := p) (b := e.val) (ε := fun _ => 1)
    (fun _ => one_mul _) e.property).1 (e.val (J 0)) (e.val (J 1))
  simp only [one_mul] at ht
  refine ht.trans (Finset.sum_congr rfl fun i _ => ?_)
  change hg.four p _ _ _ _ = components e.val 0 4 (hg.curvatureTensor p) _
  rw [components_eq_evaluate,hg.curvatureTensor_apply]
  rfl

theorem ricci_regular : RegularOn Initial.basis ∞ (hg.ricciJetTensor 0) univ := by
  rw [traced_eq hg]
  exact (hg.smooth_mixedTensor Initial.basis).contract 0 1

theorem ricci_trace (L : List Spatial) (x : Based M) (l b : Spatial) :
    jet hg (ricci_regular hg) ![l,b] L x =
      ∑ i, ∑ k, inv hg i k x * jet hg (curvature_regular hg) ![k,l,i,b] L x := by
  have hA := ordered_sum fun i => ordered_sum fun k =>
    (ordered_jet hg (curvature_regular hg) ![k,l,i,b]).inv_mul i k
  refine (ordered_jet hg (ricci_regular hg) ![l,b]).eq hA ?_ L x
  intro y
  simp only [jet_nil,traced_eq hg]
  exact traced_entry hg y l b

theorem ricci_bound (t : ℕ) (p : M) :
    hg.tensorNorm (hg.ricciJetTensor t p) ≤
      3 ^ (2+t) * (3 * length hg (curvature_regular hg) t p) := by
  obtain ⟨e⟩ := frame_nonempty hg (by simp [Harmonic.X]) p
  rw [← hg.covJets_ricci]
  refine norm_le_of_jet_bound hg (ricci_regular hg) t e
    (mul_nonneg (by norm_num) (length_nonneg _ _ _ _)) ?_
  intro J L hL
  rw [show J = ![J 0,J 1] by funext i; fin_cases i <;> rfl, ricci_trace, ← hL]
  simp only [inv_frame,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ =>
    abs_jet_le hg (curvature_regular hg) ![i,J 0,i,J 1] L e).trans_eq ?_)
  simp [Spatial,length]

end Curvature.DivCurl.Recovery.Commute
