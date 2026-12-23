import Curvature.Connection.Setting.LeafNorm
import Curvature.Introduction.Size
import Curvature.Recovery.ProductData
import Curvature.Recovery.Setting.Bounds

/-!
# Reference cap recovery data

Definition `st:fm177-1:cap-setting`. The slab is a framed product `[0,S] × ℝ³` with a potential of
six independent lowered entries for each matrix. On each leaf the ordered size `n_j` collects the
frame jets of the fields and `D_j` the intrinsic norms of the Ricci tensor and the second form,
which are those of `IsRiemannian.intrinsicSize`. The scalar inequalities concern all smooth
functions on the leaf.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Recovery

open Connection (Setting)
open Green (covectorLength)
open Harmonic (X laplacian volumeMeasure)
open LeafHessian (second)

/-! ### Scalar inequalities -/

section Leaf

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {b : BilinearField 𝓘(ℝ,X) N}

/-- The scalar inequalities (b) on one leaf, for every smooth real function. -/
structure CapInequalities (hb : IsRiemannian 𝓘(ℝ,X) b) (F : LeafInverse.Frame b)
    (CS CH : ℝ) : Prop where
  embedding : ∀ u : N → ℝ, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u →
    (∃ q : ℝ≥0∞, 1 ≤ q ∧ q < ⊤ ∧ MemLp u q (volumeMeasure hb)) →
    MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) u)) 2 (volumeMeasure hb) →
    eLpNorm u 6 (volumeMeasure hb) ≤ ENNReal.ofReal CS * slope hb 2 u
  bounded : ∀ u : N → ℝ, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u → MemLp u 6 (volumeMeasure hb) →
    MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) u)) 6 (volumeMeasure hb) →
    eLpNorm u ⊤ (volumeMeasure hb) ≤
      ENNReal.ofReal CS * (eLpNorm u 6 (volumeMeasure hb) + slope hb 6 u)
  second : ∀ u : N → ℝ, ContMDiff 𝓘(ℝ,X) 𝓘(ℝ,ℝ) ∞ u → MemLp u 6 (volumeMeasure hb) →
    MemLp (covectorLength b (mvfderiv 𝓘(ℝ,X) u)) 2 (volumeMeasure hb) →
    MemLp (laplacian hb u) 2 (volumeMeasure hb) →
    eLpNorm (second F u) 2 (volumeMeasure hb) ≤
      ENNReal.ofReal CH * eLpNorm (laplacian hb u) 2 (volumeMeasure hb)

end Leaf

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  {C : Setting I g t}

/-! ### The sizes on a leaf -/

section Slab

variable {J : Time.Interval} {P : J → Type*}
  [∀ s, TopologicalSpace (P s)] [∀ s, ChartedSpace X (P s)]
  [∀ s, IsManifold 𝓘(ℝ,X) ∞ (P s)] [∀ s, SecondCountableTopology (P s)]
  [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] {j : ∀ s, P s → M}
  (h : FramedSlab C J P j)

namespace FramedSlab

include h in
omit [∀ s, SecondCountableTopology (P s)] [∀ s, MeasurableSpace (P s)] [∀ s, BorelSpace (P s)] in
/-- The second fundamental form of a leaf is a smooth tensor. -/
theorem leafForm_regular (s : J) : Coarea.RegularTensor 𝓘(ℝ,X) Initial.basis ∞
    (Tensor.ofFormField (C.leafK 𝓘(ℝ,X) (j s))) := C.regular_leafK (h.level s) Initial.basis

/-- The size `n_m(s)` of the ordered jets of `𝐑, A, TA, B, TB`. -/
def orderedSize (B : Cartan.Potential I M) (m : ℕ) (s : J) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range (m + 1), (h.leaves.slice 2 (jet C i (curvatureField C)) s +
    h.leaves.slice 2 (jet C (i + 1) (upper C.spatialA)) s +
    h.leaves.slice 2 (jet C i (time C (upper C.spatialA))) s +
    h.leaves.slice 2 (jet C (i + 2) (upper B.B)) s +
    h.leaves.slice 2 (jet C (i + 1) (time C (upper B.B))) s)

/-- The size `D_m(s) = η + ∑ (‖∇^i Ric‖₂ + ‖∇^(i+1) k‖₂)` with intrinsic norms on the leaf. -/
def geometricSize (η : ℝ) (m : ℕ) (s : J) : ℝ≥0∞ :=
  ENNReal.ofReal η + (C.spatial (h.level s)).intrinsicSize (h.leafForm_regular s) m

end FramedSlab

end Slab

/-! ### The cap data -/

/-- **Definition** `st:fm177-1:cap-setting`. The slab `P` is a maximal vacuum Coulomb slab with
normal product `[0,S] × ℝ³`, lapse in `[1/2,1]` and leaf metrics comparable with constant `Λ`.
By `FramedProduct.ofChart` the other fields of `P` follow from these data. -/
structure CapSetting {S Λ : ℝ} (P : FramedProduct C 0 S Λ) (B : Cartan.Potential I M)
    (η L CS CH : ℝ) : Prop where
  positive : 0 < η
  small : η ≤ 1
  one_le : 1 ≤ L
  one_le_S : 1 ≤ CS
  one_le_H : 1 ≤ CH
  potential_six : ∀ s, P.slab.leaves.slice 6 (upper B.B) s < ⊤
  potential_grad : ∀ s, P.slab.leaves.slice 2 (grad C (upper B.B)) s < ⊤
  poisson : ∀ (i : Fin 3) (α β : Fin 4) (p : M),
    -C.lap (fun q => B.B i q α β) p = curlA C i p α β
  /-- (a), the first bound -/
  low : ∀ s, P.slab.leaves.meet (upper C.spatialA) [2,6] s +
      P.slab.leaves.slice 6 (upper fun _ : Unit => C.A 0) s +
      P.slab.leaves.slice 3 (accelerationField C) s +
      P.slab.leaves.meet (grad C (upper B.B)) [2,6] s +
      P.slab.leaves.slice 6 (time C (upper B.B)) s + P.slab.orderedSize B 0 s ≤
    ENNReal.ofReal (L * η)
  /-- (a), the gradient of `A₀` -/
  low_grad : ∀ s, P.slab.leaves.slice 2 (grad C (upper fun _ : Unit => C.A 0)) s ≤
    ENNReal.ofReal (L * η ^ 2)
  /-- (b) -/
  scalar : ∀ s, CapInequalities (C.spatial (P.slab.level s)) (spatialFrame C (P.slab.level s)) CS CH
  /-- (c), derivatives of order zero and more -/
  finite : ∀ (r : ℕ) (s), P.slab.leaves.slice 2 (jet C r (curvatureField C)) s < ⊤ ∧
    P.slab.leaves.slice 2 (jet C r (upper C.spatialA)) s < ⊤ ∧
    P.slab.leaves.slice 2 (jet C r (time C (upper C.spatialA))) s < ⊤
  /-- (c), derivatives of positive order -/
  finite_pos : ∀ (r : ℕ) (s),
    P.slab.leaves.slice 2 (jet C (r + 1) (upper fun _ : Unit => C.A 0)) s < ⊤ ∧
    P.slab.leaves.slice 2 (jet C (r + 1) (grad C (upper B.B))) s < ⊤ ∧
    P.slab.leaves.slice 2 (jet C (r + 1) (time C (upper B.B))) s < ⊤

/-- The jets of the gradient are the jets of one order more. -/
theorem jet_grad {κ : Type*} [Fintype κ] (U : M → κ → ℝ) (r : ℕ) (p : M) :
    DivCurl.arrayNorm (jet C r (grad C U) p) = DivCurl.arrayNorm (jet C (r + 1) U p) := by
  let e : (Fin r → Fin 3) × (Fin 1 → Fin 3) × κ ≃ (Fin r → Fin 3) × Fin 3 × κ :=
    (Equiv.refl _).prodCongr ((Equiv.funUnique (Fin 1) (Fin 3)).prodCongr (Equiv.refl κ))
  rw [jet_add,← DivCurl.arrayNorm_reindex e]
  refine congrArg _ (funext fun ⟨w,v,b⟩ => ?_)
  let W (n : ℕ) (w : Fin n → Fin 3) : List (Fin 4) := (List.ofFn w).map Fin.succ
  have h₁ : jet C r (grad C U) p (w,v 0,b) = _ :=
    words_words C (W r) (fun i : Fin 3 => [i.succ]) p w (v 0) b
  have h₂ : jet C r (jet C 1 U) p (w,v,b) = _ := words_words C (W r) (W 1) p w v b
  refine h₁.trans (.trans ?_ h₂.symm)
  simp only [W]
  rw [List.ofFn_succ,List.ofFn_zero]
  rfl

namespace CapSetting

variable {S Λ : ℝ} {P : FramedProduct C 0 S Λ} {B : Cartan.Potential I M} {η L CS CH : ℝ}

/-- Every ordered size is finite, by the memberships (c). -/
theorem orderedSize_lt_top (h : CapSetting P B η L CS CH) (m : ℕ) (s : P.J) :
    P.slab.orderedSize B m s < ⊤ := by
  refine ENNReal.sum_lt_top.mpr fun i _ => ?_
  have hB : P.slab.leaves.slice 2 (jet C (i + 2) (upper B.B)) s =
      P.slab.leaves.slice 2 (jet C (i + 1) (grad C (upper B.B))) s := by
    simp only [Leaves.slice,jet_grad]
  rw [hB]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨(h.finite i s).1,(h.finite (i + 1) s).2.1⟩,(h.finite i s).2.2⟩,
    (h.finite_pos i s).2.1⟩,(h.finite_pos i s).2.2⟩

end CapSetting

end Curvature.Recovery
