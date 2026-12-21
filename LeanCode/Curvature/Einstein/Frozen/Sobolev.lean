import Curvature.Einstein.Frozen.Rows
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.Holder

/-!
# The Sobolev slice of the frozen reduction

The bound on the region makes each matrix multiplier an L² multiplier
even for merely measurable coefficients. The row identity holds on
representatives and hence in L². The mixed-derivative hypothesis is
agreement of the two L² classes. No integrability of the undifferentiated
u is needed for the action of the lower-order block.

See `st:einstein-a:frozen-system`.
-/

open Filter Matrix Module Set MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Einstein.Frozen
open Wave (Eucl Operator)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ℕ}

theorem memLp_pack {u v : α → Eucl q} {w : Fin 3 → α → Eucl q}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hw : ∀ i, MemLp (w i) 2 μ) :
    MemLp (fun x => pack (u x) (v x) (fun i => w i x)) 2 μ := by
  apply MemLp.of_eval_piLp
  intro i
  obtain ⟨⟨j,k⟩,rfl⟩ := (finProdFinEquiv (m := 5) (n := q)).surjective i
  change MemLp (fun x => pack (u x) (v x) (fun i => w i x) (index j k)) 2 μ
  simp only [pack_apply]
  cases j using Fin.cases with
  | zero => exact hu.eval_piLp k
  | succ j =>
    cases j using Fin.cases with
    | zero => exact hv.eval_piLp k
    | succ i => exact (hw i).eval_piLp k

theorem memLp_jet {u : α → Eucl q} {v : α → Fin 4 → Eucl q}
    (hu : MemLp u 2 μ) (hv : ∀ i, MemLp (fun x => v x i) 2 μ) :
    MemLp (fun x => jet (u x) (v x)) 2 μ :=
  memLp_pack hu (hv 0) (fun j => hv j.succ)

theorem memLp_source {f : α → Eucl q} (hf : MemLp f 2 μ) :
    MemLp (fun x => source (f x)) 2 μ :=
  memLp_pack MemLp.zero hf.neg (fun _ => MemLp.zero)

variable {K : Region} {z : α → Sym 4}

/-- Every continuous operator-valued coefficient on the compact
region defines a bounded measurable multiplier. -/
theorem memLp_multiplier {m : ℕ} {L : Mat 4 → Operator m}
    (hL : ContinuousOn L {z | IsUnit z}) (hz : AEStronglyMeasurable z μ)
    (hK : ∀ᵐ x ∂μ, z x ∈ K.carrier) {u : α → Eucl m} (hu : MemLp u 2 μ) :
    MemLp (fun x => L (z x).val (u x)) 2 μ := by
  classical
  letI : MeasurableSpace (Sym 4) := borel (Sym 4)
  letI : BorelSpace (Sym 4) := ⟨rfl⟩
  letI : MeasurableSpace (Operator m) := borel (Operator m)
  letI : BorelSpace (Operator m) := ⟨rfl⟩
  let C := fun a : Sym 4 => L a.val
  have hc : ContinuousOn C K.carrier :=
    hL.comp continuous_subtype_val.continuousOn (fun _ ha => K.unit ha)
  obtain ⟨B,hB⟩ := K.compact.exists_bound_of_continuousOn hc
  have hm : AEStronglyMeasurable (fun x => C (z x)) μ := by
    have H := hc.measurable_piecewise (continuousOn_const (c := (0 : Operator m)))
      K.compact.measurableSet
    exact (H.comp_aemeasurable hz.aemeasurable).aestronglyMeasurable.congr
      (hK.mono fun _ hx => piecewise_eq_of_mem _ _ _ hx)
  have he : Continuous (Function.uncurry (fun A : Operator m => fun x : Eucl m => A x)) :=
    continuous_fst.clm_apply continuous_snd
  exact hu.of_le_mul (c := B) (he.comp_aestronglyMeasurable₂ hm hu.1)
    (hK.mono fun x hx => (C (z x)).le_of_opNorm_le (hB _ hx) _)

variable {u F : α → Eucl q} {p : α → Fin 4 → Eucl q} {D : α → Fin 4 → Fin 4 → Eucl q}

def sliceLHS (z : α → Sym 4) (u : α → Eucl q) (p : α → Fin 4 → Eucl q)
    (D : α → Fin 4 → Fin 4 → Eucl q) (x : α) : State q :=
  firstOrder (z x).val (jet (u x) (p x)) (fun i => jet (p x i) (D x i))

theorem memLp_rows (hz : AEStronglyMeasurable z μ) (hK : ∀ᵐ x ∂μ, z x ∈ K.carrier)
    (hp : ∀ i, MemLp (fun x => p x i) 2 μ)
    (hD : ∀ i j, MemLp (fun x => D x i j) 2 μ) (u : α → Eucl q) :
    MemLp (fun x => A₀ q (z x).val (jet (p x 0) (D x 0))) 2 μ ∧
    (∀ j, MemLp (fun x => A q (z x).val j (jet (p x j.succ) (D x j.succ))) 2 μ) ∧
    MemLp (fun x => B q (jet (u x) (p x))) 2 μ := by
  refine ⟨memLp_multiplier (A₀_smooth q).continuousOn hz hK
    (memLp_jet (v := fun x => D x 0) (hp 0) (hD 0)),fun j => ?_,?_⟩
  · exact memLp_multiplier (A_smooth q j).continuousOn hz hK
      (memLp_jet (v := fun x => D x j.succ) (hp j.succ) (hD j.succ))
  · simp only [jet,B_pack]
    exact memLp_pack (hp 0).neg MemLp.zero (fun _ => MemLp.zero)

theorem reduction_L2 (hz : AEStronglyMeasurable z μ) (hK : ∀ᵐ x ∂μ, z x ∈ K.carrier)
    (hp : ∀ i, MemLp (fun x => p x i) 2 μ)
    (hD : ∀ i j, MemLp (fun x => D x i j) 2 μ) (hF : MemLp F 2 μ)
    (hm : ∀ j : Fin 3, (fun x => D x 0 j.succ) =ᵐ[μ] (fun x => D x j.succ 0))
    (hf : (fun x => contraction (z x).val (D x)) =ᵐ[μ] F) (u : α → Eucl q) :
    ∃ hL : MemLp (sliceLHS z u p D) 2 μ,
      hL.toLp _ = (memLp_source hF).toLp _ := by
  obtain ⟨ht,hs,hb⟩ := memLp_rows hz hK hp hD u
  refine ⟨(ht.add (memLp_finsetSum Finset.univ (fun j _ => hs j))).add hb,?_⟩
  rw [MemLp.toLp_eq_toLp_iff]
  filter_upwards [ae_all_iff.mpr hm,hf] with x hx he
  exact (reduction_iff (symm (z x)) (u x) (p x) (D x) hx (F x)).mpr he

end Curvature.Einstein.Frozen
