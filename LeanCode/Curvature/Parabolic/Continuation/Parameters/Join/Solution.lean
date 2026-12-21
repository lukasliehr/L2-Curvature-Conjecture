import Curvature.Parabolic.Continuation.Parameters.Join.Local
import Curvature.Initial.Local.Maximal.Regular

/-!
# Joining the Sobolev paths across the selected windows

For `sc:paracont:parameters` the domain of the joined solution is
half open. Each included time has a relative neighbourhood covered
by one window. The common path therefore retains all time derivatives,
including the initial one-sided derivatives.
-/

open Filter MeasureTheory Metric Set
open scoped Topology ContDiff
noncomputable section

namespace Curvature.Parabolic.Continuation.Parameters.Join
open Sobolev (Domain Hs)
open Graph (Plane)
open Windows (Window Cover)
open Initial.Local.Maximal (Solves ofPath)

variable {d : ℕ} {p : Parameters d} {l : p.Λ} {δ : ℝ} {z : Domain d}

def interval (C : Cover p l) (δ : ℝ) := domain p.a ↑(p.b+δ+C.T/4)

theorem local_time (C : Cover p l) (hw : 4*δ ≤ C.T)
    {t : ℝ} (ht : t ∈ interval C δ) :
    ∃ i ≤ C.n, Icc (C.b i) (C.b i+C.T) ∈ 𝓝[interval C δ] t := by
  have ht' : t ∈ Ico p.a (p.b+C.T/2) :=
    ⟨ht.1,(WithTop.coe_lt_coe.mp ht.2).trans_le (by linarith)⟩
  obtain ⟨i,hi,hu⟩ := near C ht'
  exact ⟨i,hi,nhdsWithin_mono _ (show interval C δ ⊆ Ici p.a from fun _ h => h.1) hu⟩

def joined (C : Cover p l) (hw : 4*δ ≤ C.T) (hz : z ∈ C.U) : Path (interval C δ) where
  order j := order p j z
  common j t ht := by
    obtain ⟨i,hi,hm⟩ := local_time C hw ht
    have hu := mem_of_mem_nhdsWithin ht hm
    rw [order_eq (C.window i hi) hz hu,order_eq (C.window i hi) hz hu]
    exact (Windows.path (C.window i hi).family hz).common j t hu
  smooth j _ _ _ hs t ht := by
    obtain ⟨i,hi,hm⟩ := local_time C hw (hs ht)
    have hu := mem_of_mem_nhdsWithin (hs ht) hm
    exact (((C.smooth_time hi hz j t hu).mono_of_mem_nhdsWithin hm).congr_of_eventuallyEq_of_mem
      (Eventually.mono hm fun _ h => order_eq (C.window i hi) hz h j) (hs ht)).mono hs

theorem joined_solves (C : Cover p l) (hw : 4*δ ≤ C.T) (hz : z ∈ C.U) :
    Solves (p.g z) (p.k z) (joined C hw hz) := by
  intro t ht x
  obtain ⟨i,hi,hm⟩ := local_time C hw ht
  have hu := mem_of_mem_nhdsWithin ht hm
  let W := C.window i hi
  have he (y : Plane) : (fun r => (joined C hw hz).height (r,y)) =ᶠ[𝓝[interval C δ] t]
      fun r => (Windows.path W.family hz).height (r,y) :=
    Eventually.mono hm fun r hr => congrArg (r + ·) (value_eq W hz hr y)
  rw [Windows.slice_rhs (p.g z) (p.k z)
    (show ∀ y, (joined C hw hz).height (t,y) = (Windows.path W.family hz).height (t,y)
      from fun y => (he y).eq_of_nhdsWithin ht)]
  exact ((W.equation z hz t hu x).mono_of_mem_nhdsWithin hm).congr_of_eventuallyEq_of_mem
    (he x) ht

def extension (C : Cover p l) (hδ : 0 ≤ δ) (hw : 4*δ ≤ C.T) (hz : z ∈ C.U) :
    ClosedSolution (p.g z) (p.k z) p.a (p.b+δ) where
  ordered := p.span.le.trans (le_add_of_nonneg_right hδ)
  δ := C.T/4
  positive := div_pos C.positive (by norm_num)
  extension := ofPath (WithTop.coe_lt_coe.mpr (by linarith [p.span,C.positive]))
    (joined C hw hz) (joined_solves C hw hz)

theorem extension_exists (p : Parameters d) (hδ : 0 ≤ δ) (hz : z ∈ region p δ) :
    ∃ u : ClosedSolution (p.g z) (p.k z) p.a (p.b+δ),
      δ ≤ u.δ ∧ (fun w => value p (z,w)) = u.r := by
  obtain ⟨l,C,hu,hw⟩ := hz
  exact ⟨extension C hδ hw hu,show δ ≤ C.T/4 by linarith,rfl⟩

end Curvature.Parabolic.Continuation.Parameters.Join
