import Curvature.Optical.Negative.Bianchi.Fields

/-!
# An oriented screen frame for Bianchi

For `st:mainresultpres:retained-null:bianchi` keep the same frame
on its open neighbourhood. Algebraic identities hold at every point
there. Vanishing of the projected derivatives is only at the centre.
-/

open Filter Module Set IsManifold Bundle TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Bianchi
open NormalFoliation
open Tensor (oneFormEquiv)
open Bel.Null (Index J axis)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "Field" => TangentField (ℝ × E) (I × M)
local notation "Form" => Tensor.Field (ℝ × E) (I × M) 0 1

structure Frame (f : Negative a O) (o : f.Oriented) (p : I × M) where
  W : Set (I × M)
  ho : IsOpen W
  hw : W ⊆ O
  e : Index → Field
  mem : p ∈ W
  frame : (f.screen.restrict ho hw).IsFrame e
  positive : ∀ q ∈ W, f.volume o q ![a.T q,f.V q,e 0 q,e 1 q] = 1
  normal : ∀ X i, f.screen.vectorDerivative X (e i) p = 0

namespace Frame

variable {f : Negative a O} {o : f.Oriented} {p q : I × M}
    (F : Frame f o p)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem exists_frame (f : Negative a O) (o : f.Oriented) (hp : p ∈ O) : Nonempty (Frame f o p) := by
  obtain ⟨W,ho,hw,e,hm,he,hs,hZ⟩ := f.screen_frame o hp
  exact ⟨⟨W,ho,hw,e,hm,he,hs,hZ⟩⟩

include F in
theorem hp : p ∈ O := F.hw F.mem

def basis (hq : q ∈ F.W) : Basis Index ℝ (f.screen.fibre q).plane :=
  (F.frame.basis_at hq).choose

theorem ortho (hq : q ∈ F.W) :
    Observer.OrthoFrame (f.screen.fibre q).gamma (F.basis hq) :=
  (F.frame.basis_at hq).choose_spec.1

theorem basis_val (hq : q ∈ F.W) (i : Index) : (F.basis hq i).val = F.e i q :=
  (F.frame.basis_at hq).choose_spec.2 i

def comp (u : Form) (i : Index) := oneFormEquiv _ (u p) (F.e i p)

def matrix (H : Tensor.Field (ℝ × E) (I × M) 0 2) (i j : Index) : ℝ :=
  letI := tangent_finite A p
  bilinear (H p) (F.e i p) (F.e j p)

theorem adapted (hq : q ∈ F.W) :
    ∃ b : Basis Slot ℝ (TangentSpace A q),
      Observer.LorentzFrame (a.smooth.flat q).toLinearMap b 0 ∧
      b.orientation = o.fibre q ∧ b 0 = a.T q ∧ b 3 = f.V q ∧ ∀ i, axis b i = F.e i q := by
  letI := tangent_finite A q
  have hd : finrank ℝ (TangentSpace A q) = 4 := (tangent_finrank (I := A) q).trans f.dimension_four
  obtain ⟨b,hb,ht,hn,ha⟩ := Contraction.adapted (f.screen.validAt (F.hw hq)) (F.ortho hq) hd
  have hb' : Observer.LorentzFrame (a.smooth.flat q).toLinearMap b 0 := hb
  have he (i) := (ha i).trans (F.basis_val hq i)
  refine ⟨b,hb',ScreenAlgebra.orientation hb' ?_,ht,hn,he⟩
  rw [ht,hn,he,he]
  exact F.positive q hq

theorem area (hq : q ∈ F.W) (i j : Index) :
    letI := tangent_finite A q
    Contraction.area (f.screen.fibre q) (o.fibre q) (F.basis hq i) (F.basis hq j) = J i j := by
  letI := tangent_finite A q
  obtain ⟨b,hb,ho,ht,hn,ha⟩ := F.adapted hq
  have h := ScreenAlgebra.epsilon_eq hb ho i j
  rw [ScreenAlgebra.epsilon,ht,hn,ha,ha] at h
  rw [Contraction.area_apply,F.basis_val,F.basis_val]
  exact h

theorem star (u : Form) (i : Index) :
    F.comp (f.star o u) i = ∑ j, J i j * F.comp u j := by
  letI := tangent_finite A p
  have h := f.star_sum o F.hp (F.ortho F.mem) u (F.basis F.mem i)
  simp only [F.area, F.basis_val] at h
  exact h

theorem sharp (u : Form) :
    f.screen.sharp u p = ∑ i, F.comp u i • F.e i p := by
  letI := tangent_finite A p
  let v : (f.screen.fibre p).plane := ⟨_,f.screen.sharp_mem F.hp u⟩
  have he (i) : (F.basis F.mem).repr v i = F.comp u i := by
    rw [← (F.ortho F.mem).coord]
    exact (f.screen.sharp_pair u (F.basis F.mem i)).trans
      (congrArg (oneFormEquiv _ (u p)) (F.basis_val F.mem i))
  have hs := congrArg (f.screen.fibre p).plane.subtype ((F.basis F.mem).sum_repr v).symm
  rw [map_sum] at hs
  refine hs.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_smul, he]
  exact congrArg (F.comp u i • ·) (F.basis_val F.mem i)

theorem dot (H : Tensor.Field (ℝ × E) (I × M) 0 2) (u : Form) (i : Index) :
    F.comp (f.screen.dot H u) i = ∑ j, F.matrix H i j * F.comp u j := by
  letI := tangent_finite A p
  have ht := f.screen.dot_apply H u (F.basis F.mem i)
  rw [F.basis_val, F.sharp, map_sum] at ht
  exact ht.trans (Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl)

theorem trace (H : Tensor.Field (ℝ × E) (I × M) 0 2) :
    f.screen.trace H p = ∑ i, F.matrix H i i := by
  letI := tangent_finite A p
  have h := f.screen.trace_sum F.hp (F.ortho F.mem) H
  simp only [F.basis_val] at h
  exact h

theorem L_e (i : Index) : a.smooth.cov f.L (F.e i) p = F.comp f.zetaBar i • f.L p := by
  rw [f.L_derivative_screen F.mem (F.frame.vector i), F.normal, zero_add]
  rfl

theorem e_e (i j : Index) :
    a.smooth.cov (F.e i) (F.e j) p =
      (F.matrix f.chiBar i j / 2) • f.L p + (F.matrix f.chi i j / 2) • f.B p := by
  letI := tangent_finite A p
  rw [f.screen_derivative_screen F.mem (F.frame.vector j) (F.e i) ((F.frame.vector i).2 p F.mem),
    F.normal, zero_add]
  rfl

theorem e_L (i : Index) :
    a.smooth.cov (F.e i) f.L p =
      (∑ j, F.matrix f.chi i j • F.e j p) - F.comp f.kappa i • f.L p := by
  letI := tangent_finite A p
  have h := (f.screen_rows F.hp (F.ortho F.mem) i).1
  simp only [F.basis_val] at h
  exact h

theorem e_B (i : Index) :
    a.smooth.cov (F.e i) f.B p =
      (∑ j, F.matrix f.chiBar i j • F.e j p) + F.comp f.kappa i • f.B p := by
  letI := tangent_finite A p
  have h := (f.screen_rows F.hp (F.ortho F.mem) i).2
  simp only [F.basis_val] at h
  exact h

end Frame
end Curvature.Optical.Bianchi
