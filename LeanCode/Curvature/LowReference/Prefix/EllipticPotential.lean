import Curvature.Coulomb.TimeRecord.Potential
import Curvature.NormalRecord.Fields
import Curvature.NormalRecord.Potential
import Curvature.ProductSlab.Potential.Data

/-!
# The normalized potential of the record in the original labels

For `st:fd180-2:elliptic`. The independent entries of the normalized potential of a normal record
give a triple of lowered skew matrices in the original labels, smooth up to both caps. On every
leaf the labels are an isometry onto the leaf of the slab, and `I/2 ≤ g ≤ 2I` compares the norms.
So the weak equation of the leaf becomes the weak equation in the labels, and the triple with the
first internal index raised is a potential of the collar data.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.NormalRecord

open Bel (ChartPoint)
open Connection (lower sign)
open Harmonic (X)
open Initial.Annulus (Parameters)
open LowReference (IsPotential LeafPoisson)
open Optical.Lapse (Framed leafPoisson_const_mul lower_lower slab)
open Strategy (Pair)
open Strategy.Slab (skew skew_symm)
open Terminal (curl_label labelCurl leafLabel leafLabel_metric)
open WeylArray (epsilon)

universe u

/-- Every entry of a skew matrix is a multiple by `1`, `-1` or `0` of an independent one, with the
same factor for the connection matrices of all framed products. -/
theorem skew_factor (α β : Fin 4) : ∃ (c : ℝ) (q : Pair), (∀ U : Pair → ℝ, skew U α β = c * U q) ∧
    ∀ {s : ℝ} (G : Framed s) (μ : Fin 4), ∀ z ∈ slab s,
      G.conn μ α β z = c * G.conn μ q.val.1 q.val.2 z := by
  rcases lt_trichotomy α β with h | rfl | h
  · exact ⟨1,⟨(α,β),h⟩,fun U => by rw [skew,dif_pos h,one_mul],fun _ _ _ _ => (one_mul _).symm⟩
  · exact ⟨0,⟨(0,1),by decide⟩,fun U => by simp [skew],fun G μ z hz => by
      rw [G.conn_diag hz,zero_mul]⟩
  · exact ⟨-1,⟨(β,α),h⟩,fun U => by rw [skew,dif_neg h.not_gt,dif_pos h,neg_one_mul],
      fun G μ z hz => by rw [G.conn_skew hz,neg_one_mul]⟩

/-- The lowered curl of the connection has the same factors. -/
theorem loweredCurl_factor {s : ℝ} (G : Framed s) {α β : Fin 4} {c : ℝ} {q : Pair}
    (h : ∀ μ : Fin 4, ∀ z ∈ slab s, G.conn μ α β z = c * G.conn μ q.val.1 q.val.2 z) (i : Fin 3)
    {z : ChartPoint} (hz : z ∈ slab s) : G.loweredCurl i z α β = c * labelCurl G (i,q) z := by
  change ∑ j, ∑ l, epsilon i j l * G.ds (G.conn l.succ α β) j z =
    c * ∑ j, ∑ l, epsilon i j l * G.ds (G.conn l.succ q.val.1 q.val.2) j z
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [G.ds_congr hz (h l.succ) j,G.ds_const_mul (G.conn_smooth _ _ _) hz c j]
  ring

namespace Record

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {L : Low p} {μ : Multipliers L} {ε : ℝ} (N : Record.{u} μ ε)

/-- The normalized potential of the record as a triple of lowered skew matrices in the original
labels. -/
def potentialMatrix (i : Fin 3) (z : ChartPoint) : Connection.Mat :=
  Matrix.of (skew fun q => N.B (i,q) (N.product z))

theorem potentialMatrix_pair (i : Fin 3) (q : Pair) (z : ChartPoint) :
    N.potentialMatrix i z q.val.1 q.val.2 = N.B (i,q) (N.product z) := dif_pos q.property

theorem potentialMatrix_skew (i : Fin 3) (z : ChartPoint) (α β : Fin 4) :
    N.potentialMatrix i z α β = -N.potentialMatrix i z β α :=
  skew_symm (fun q => N.B (i,q) (N.product z)) α β

/-- The independent entries are smooth in the labels up to both caps. -/
theorem potential_labels (a : Fin 3 × Pair) :
    ContDiffOn ℝ ∞ (fun z : ChartPoint => N.B a (N.product z)) (slab N.S) :=
  Framed.regular (Optical.Lapse.Labels.scalar_smooth (N.datum.R.S.coords_product N.datum.R.label)
    (N.potential.smooth a))

theorem potentialMatrix_smooth (i : Fin 3) (α β : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => N.potentialMatrix i z α β) (slab N.S) := by
  obtain ⟨c,q,h,-⟩ := skew_factor α β
  exact (contDiffOn_const.mul (N.potential_labels (i,q))).congr fun z _ =>
    h fun q => N.B (i,q) (N.product z)

/-- Every independent entry solves the weak equation of the leaf in the labels. -/
theorem potential_weak {t : ℝ} (ht : t ∈ Icc 0 N.S) (a : Fin 3 × Pair) :
    LeafPoisson N.datum.framed t (fun x => labelCurl N.datum.framed a (t,x))
      fun x => N.B a (N.product (t,x)) := by
  let S := N.datum.R.S
  have P := S.coords_product N.datum.R.label
  have h := Coulomb.TimeRecord.leafPoisson_of_weak (S.riemannian ⟨t,ht⟩) (leafLabel S P ⟨t,ht⟩)
    one_le_two (N.comparable ht) ht (leafLabel_metric S P ⟨t,ht⟩)
      (N.potential.potential ⟨t,ht⟩ ht a).solution
  have he : (fun x : X => labelCurl N.datum.framed a (t,x)) =
      fun x => S.curlA a (leafLabel S P ⟨t,ht⟩ x).val :=
    funext fun x => curl_label S P a ⟨ht,mem_univ _⟩
  rw [he]
  exact h

/-- The triple with the first internal index raised solves `-Δ_g B = curl A` in `Ḣ¹` on every leaf,
in the sense of real compact tests. -/
theorem potentialMatrix_weak :
    IsPotential N.datum.framed fun i z => lower (N.potentialMatrix i z) := by
  intro t ht i α β
  obtain ⟨c,q,hU,hG⟩ := skew_factor α β
  have h := leafPoisson_const_mul (N.potential_weak ht (i,q)) (sign α * c)
  have h₁ : (fun x : X => LowReference.curl N.datum.framed i (t,x) α β) =
      fun x => sign α * c * labelCurl N.datum.framed (i,q) (t,x) := funext fun x => by
    have hz : ((t,x) : ChartPoint) ∈ slab N.S := ⟨ht,mem_univ x⟩
    rw [← lower_lower (LowReference.curl N.datum.framed i (t,x)),N.datum.framed.lower_curl hz i]
    change sign α * N.datum.framed.loweredCurl i (t,x) α β = _
    rw [loweredCurl_factor N.datum.framed (hG N.datum.framed) i hz,mul_assoc]
  have h₂ : (fun x : X => lower (N.potentialMatrix i (t,x)) α β) =
      fun x => sign α * c * N.B (i,q) (N.product (t,x)) := funext fun x => by
    change sign α * skew (fun q => N.B (i,q) (N.product (t,x))) α β = _
    rw [hU,mul_assoc]
  change LeafPoisson N.datum.framed t (fun x : X => LowReference.curl N.datum.framed i (t,x) α β)
    fun x : X => lower (N.potentialMatrix i (t,x)) α β
  rw [h₁,h₂]
  exact h

end Record

end Curvature.NormalRecord
