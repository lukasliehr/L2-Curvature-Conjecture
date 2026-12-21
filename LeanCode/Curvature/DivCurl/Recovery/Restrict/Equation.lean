import Curvature.DivCurl.Recovery.Restrict.Components
import Curvature.DivCurl.Recovery.Insertion.Derivative
import Curvature.DivCurl.Recovery.Commute.Jets

/-!
# The old slots of a differentiated restriction

Step 2 of `st:a21-intrinsic-recovery:bounds`. Use a tuple of full
ambient labels on the right, with a zero for every normal position.
An arbitrary basis is essential here. The two indices of the inverse
metric are kept separate until after all differentiations.
-/

open Module Set Manifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum
open Tensor Tensor.WeightedContractions Recovery.Commute
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace K N] [FiniteDimensional ℝ F]
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)

def slotJet (a : ℕ) (w : Fin (4+a) → Slot) :=
  jet h.spatial (h.U_regular Initial.basis a (slotNormals w)) (freeIndices w)

theorem slotJet_nil (a : ℕ) (w : Fin (4+a) → Slot) (p : M)
    (e : Basis Spatial ℝ (TangentSpace I p)) :
    letI := tangent_finite J (j p)
    h.slotJet a w [] ⟨p,e⟩ = covariantEquiv _ _ (h.W a p)
      (Fin.cons (α := fun _ => TangentSpace J (j p)) (T p)
        (fun i => mfderiv I J j p (e i)) ∘ w) :=
  h.restricted_component a e w

private theorem kSharp_expansion (p : M) (e : Basis Spatial ℝ (TangentSpace I p))
    (i b : Spatial) :
    e.repr (h.kSharp p (e i)) b = ∑ c, inv h.spatial b c ⟨p,e⟩ * h.k p (e i) (e c) := by
  let L := h.spatial.flat p
  let k := (h.k p).toBilinForm (e i)
  have he := congrArg (fun l => e.dualBasis b (L.symm l)) (e.dualBasis.sum_repr k).symm
  simp only [map_sum,map_smul,smul_eq_mul,Module.Basis.dualBasis_repr] at he
  rw [← Module.Basis.dualBasis_apply]
  change e.dualBasis b (L.symm k) = _
  rw [he]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_comm,inv,entry,SmoothMetric.inverseTensorField]
  dsimp only
  rw [inverseTensor_components _ _ _ (h.spatial.symm p),inverse_entry e L (h.spatial.symm p)]
  rfl

def secondJet (i b : Spatial) := jet h.spatial (h.k_smooth Initial.basis) ![i,b]

theorem secondJet_nil (i b : Spatial) (p : M) (e : Basis Spatial ℝ (TangentSpace I p)) :
    h.secondJet i b [] ⟨p,e⟩ = h.k p (e i) (e b) := by
  letI := tangent_finite I p
  rw [secondJet,jet_nil,entry]
  dsimp only
  rw [components_eq_evaluate,ofFormField,ofBilinear_apply]
  rfl

/-- At a temporal position sum against the inverse metric. At a spatial
position insert a normal and pay the corresponding component of k. -/
def oldSlot (a : ℕ) (τ : Finset (Fin (4+a))) (v : Fin (4+a-τ.card) → Spatial)
    (i : Spatial) (l : Fin (4+a)) (L : List Spatial) (x : Based M) : ℝ :=
  let w := slotEmbedding τ v
  Sum.elim (fun _ => ∑ b : Spatial, ∑ c : Spatial, inv h.spatial b c x *
    prod (h.secondJet i c) (h.slotJet a (Function.update w l b.succ)) L x)
    (fun m => prod (h.secondJet i (v m)) (h.slotJet a (Function.update w l 0)) L x)
    ((slotOrder τ).symm l)

private theorem oldSlot_nil (a : ℕ) (τ : Finset (Fin (4+a))) (v : Fin (4+a-τ.card) → Spatial)
    (i : Spatial) (l : Fin (4+a)) (p : M) (e : Basis Spatial ℝ (TangentSpace I p)) :
    letI := tangent_finite J (j p)
    let u := e i
    let V := arguments τ (T p) (mfderiv I J j p).toLinearMap (e ∘ v)
    h.oldSlot a τ v i l [] ⟨p,e⟩ = covariantEquiv _ _ (h.W a p)
      (Function.update V l (correction τ (T p) (mfderiv I J j p).toLinearMap
        (h.k p u) (h.kSharp p u) (e ∘ v) l)) := by
  letI := tangent_finite J (j p)
  let A := covariantEquiv _ _ (h.W a p)
  let B : Slot → TangentSpace J (j p) :=
    Fin.cons (T p) (fun b => mfderiv I J j p (e b))
  let w := slotEmbedding τ v
  dsimp only
  rw [slot_arguments]
  obtain ⟨l,rfl⟩ := (slotOrder τ).surjective l
  cases l with
  | inl l =>
    let m := slotOrder τ (.inl l)
    let f := (A.toLinearMap (B ∘ w) m).comp (mfderiv I J j p).toLinearMap
    have hh := congrArg f (e.sum_repr (h.kSharp p (e i)))
    simp only [map_sum,map_smul,smul_eq_mul,h.kSharp_expansion,Finset.sum_mul] at hh
    simp only [oldSlot,correction,Equiv.symm_apply_apply,Sum.elim_inl,
      prod_nil,h.secondJet_nil,h.slotJet_nil,Function.comp_update,Fin.cons_succ]
    refine Eq.trans ?_ hh
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [mul_assoc]
    rfl
  | inr l =>
    simp only [oldSlot,correction,Equiv.symm_apply_apply,Sum.elim_inr,prod_nil,
      h.secondJet_nil,h.slotJet_nil,Function.comp_update,Fin.cons_zero,Function.comp_apply,
      MultilinearMap.map_update_smul,smul_eq_mul]
    rfl

theorem ordered_oldSlot (a : ℕ) (τ : Finset (Fin (4+a))) (v : Fin (4+a-τ.card) → Spatial)
    (i : Spatial) (l : Fin (4+a)) : Ordered h.spatial (h.oldSlot a τ v i l) := by
  unfold oldSlot
  cases (slotOrder τ).symm l with
  | inl k =>
    exact ordered_sum fun b => ordered_sum fun c =>
      ((ordered_jet h.spatial (h.k_smooth Initial.basis) ![i,c]).prod
        (ordered_jet h.spatial (h.U_regular Initial.basis a _) _)).inv_mul b c
  | inr k =>
    exact (ordered_jet h.spatial (h.k_smooth Initial.basis) ![i,v k]).prod
      (ordered_jet h.spatial (h.U_regular Initial.basis a _) _)

theorem restrict_equation (a : ℕ) (τ : Finset (Fin (4+a))) (v : Fin (4+a-τ.card) → Spatial)
    (i : Spatial) (L : List Spatial) (x : Based M) :
    jet h.spatial (h.U_regular Initial.basis a τ) v (L ++ [i]) x =
      h.slotJet (a+1) (Fin.cons i.succ (slotEmbedding τ v)) L x -
      ∑ l, h.oldSlot a τ v i l L x := by
  have hu : Ordered h.spatial (h.slotJet (a+1) (Fin.cons i.succ (slotEmbedding τ v))) :=
    ordered_jet _ _ _
  apply Ordered.eq ((ordered_jet h.spatial (h.U_regular Initial.basis a τ) v).append [i])
    (hu.sub (ordered_sum (h.ordered_oldSlot a τ v i))) _ L x
  rintro ⟨p,e⟩
  letI := tangent_finite I p
  letI := tangent_finite J (j p)
  rw [h.slotJet_nil,Fin.comp_cons,Fin.cons_succ]
  change Tensor.components e 0 _ (h.spatial.covJets
    (h.U_regular Initial.basis a τ).coarea 1 p) (Fin.elim0,Fin.cons i v) = _
  rw [IsRiemannian.covJets_succ,IsRiemannian.covJets_zero,components_eq_evaluate,
    ← covariant_apply,Fin.comp_cons,h.U_deriv_apply]
  simp only [h.oldSlot_nil,slot_arguments]
  rfl

end Curvature.DivCurl.MaximalVacuum
