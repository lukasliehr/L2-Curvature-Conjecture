import Curvature.Registration.Prefix.JetFlux.Rows
import Curvature.Registration.Prefix.Jets.Components
import Curvature.Regional.Norms.Continuity
import Curvature.Registration.Family.Phases.Generator

/-!
# The ordered first curvature slot and the outgoing direction

For `jet:flux`, convert the actual insertion on an arbitrary ordered
tuple into the contraction in one column of the two-slot array.
Both derivative and curvature slots are indexed by the ambient frame.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.JetFlux
open ScalarRegion (projection)

open Angular (Sphere)
open ScalarRegion (normalEntry fullDerivative derivativeLength)
variable {R : UnitSlab true} (P : UnitPhase R) (θ : Sphere) (p : R.M)

def n (i : Spatial) := normalEntry R.C p (P.L θ p) i

theorem unit : ∑ i, n P θ p i ^ 2 = 1 :=
  ScalarRegion.normalEntry_unit _ _ _ (P.null θ p) (P.normalized θ p)

theorem coords (i : Spatial) :
    (R.C.frame p).dualBasis i.succ (P.L θ p) = n P θ p i := by
  rw [Basis.dualBasis_apply,R.C.coord,Connection.sign_succ,one_mul,n,normalEntry,
    map_sub,sub_apply]
  have he : R.g p (normal (𝓡∂ 4) R.g R.τ p) (R.C.e i.succ p) = 0 := by
    rw [← R.C.e_zero]
    simpa [Connection.Setting.e,Ne.symm (Fin.succ_ne_zero i)] using R.C.orthonormal p 0 i.succ
  rw [he,sub_zero]

theorem contraction (f : Slot → ℝ) :
    (∑ i, (R.C.frame p).dualBasis i (P.L θ p) * f i) = along (n P θ p) f := by
  rw [Fin.sum_univ_succ,Basis.dualBasis_apply,R.C.coord,Connection.sign_zero,
    R.C.e_zero,P.normalized θ p,neg_one_mul,neg_neg,one_mul]
  simp only [coords,along,spatial]

theorem along_derivative (f : R.M → ℝ) :
    along (n P θ p) (fun a => Connection.D (𝓡∂ 4) (R.C.e a) f p) =
      mvfderiv (𝓡∂ 4) f p (P.L θ p) := by
  rw [← contraction]
  have he := congrArg (mvfderiv (𝓡∂ 4) f p) ((R.C.frame p).sum_repr (P.L θ p))
  simp only [map_sum,map_smul,smul_eq_mul] at he
  simp only [Basis.dualBasis_apply,Connection.D,Connection.Setting.e]
  exact he

theorem n_continuous (i : Spatial) : Continuous (fun x => n P θ x i) := by
  simp_rw [← coords]
  exact Regional.continuous_L_coord P θ i.succ

theorem direction_continuous (q : ℕ) :
    Continuous (fun x => derivativeLength (fullDerivative R.C (R.w q) x (P.L θ x))) := by
  apply Continuous.sqrt
  refine continuous_finsetSum _ fun J _ => Continuous.add
    (((R.w_smooth q J).directional (P.smooth_L θ)).mdifferentiable.continuous.pow 2)
    (continuous_finsetSum _ fun i _ => Continuous.pow ?_ 2)
  have hc (i : Spatial) : Continuous (fun x => R.C.d (R.w q J) x i) :=
    ((R.w_smooth q J).directional (R.C.smooth i.succ)).mdifferentiable.continuous
  exact (hc i).sub ((n_continuous P θ i).mul (continuous_finsetSum _ fun k _ =>
    (n_continuous P θ k).mul (hc k)))

private theorem cast_word {m k : ℕ} (e : m = k) (v : Fin k → Slot) :
    List.ofFn (v ∘ Fin.cast e) = List.ofFn v := by
  subst k
  rfl

private theorem cons_word {m : ℕ} (a : Slot) (v : Fin m → Slot) :
    List.ofFn (Fin.cons (α := fun _ => Slot) a v) = a :: List.ofFn v := by
  rw [List.ofFn_succ,Fin.cons_zero]
  simp only [Fin.cons_succ]

theorem inserted_word (q : ℕ) (j : Fin (3+q) → Slot) :
    ∃ (I : List Slot) (b c d : Slot), I.length = q ∧ ∀ k : Slot,
    List.ofFn ((UnitSlab.firstCurvature q).insertNth (α := fun _ => Slot) k j) =
      I ++ [k,b,c,d] := by
  induction q with
  | zero =>
    refine ⟨[],j 0,j 1,j 2,rfl,fun k => ?_⟩
    rw [show UnitSlab.firstCurvature 0 = 0 from rfl,Fin.insertNth_zero',cons_word]
    simp [List.ofFn_succ]
  | succ q ih =>
    obtain ⟨a,l,rfl⟩ := Fin.exists_cons (n := 3+q) j
    obtain ⟨I,b,c,d,hI,he⟩ := ih l
    refine ⟨a::I,b,c,d,by simp [hI],fun k => ?_⟩
    rw [show UnitSlab.firstCurvature (q+1) = (UnitSlab.firstCurvature q).succ from rfl,
      Fin.insertNth_succ_cons,cons_word,he,List.cons_append]

theorem slot_word (q : ℕ) (j : Fin (3+(q+1)) → Slot) :
    ∃ (a : Slot) (I : List Slot) (b c d : Slot), I.length = q ∧ ∀ k : Slot,
    List.ofFn (((UnitSlab.firstCurvature (q+1)).insertNth (α := fun _ => Slot) k j) ∘
      Fin.cast (Nat.succ_add 3 (q+1))) = a :: (I ++ [k,b,c,d]) := by
  obtain ⟨a,l,rfl⟩ := Fin.exists_cons (n := 3+q) j
  obtain ⟨I,b,c,d,hI,he⟩ := inserted_word q l
  refine ⟨a,I,b,c,d,hI,fun k => ?_⟩
  rw [cast_word,show UnitSlab.firstCurvature (q+1) = (UnitSlab.firstCurvature q).succ from rfl,
    Fin.insertNth_succ_cons,cons_word,he]

end Curvature.Registration.Prefix.JetFlux
