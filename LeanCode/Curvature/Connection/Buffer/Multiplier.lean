import Curvature.Connection.Buffer.Products
import Curvature.Connection.Buffer.Sobolev
import Curvature.Einstein.State.Product.Basic

/-!
# Bilinear multiplication of a Sobolev field by a bounded Cʳ field

Lemma 39.7. On the smooth core the Leibniz expression is the actual
classical jet, hence the weak one. On the whole space we take limits
in the closed graph. The order-zero expression identifies the product
on representatives, independently of any exceptional sets.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology BoundedContinuousFunction SchwartzMap
noncomputable section

namespace Curvature.Connection.Buffer.H

open Weighted (X Index JetIndex degree)
open Mixed (derivs subindices binomial)
open Sobolev (L2Class axis Hs)
open Einstein.Iteration (productL2 productL2_ae)

variable {r : ℕ} {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

def ofSchwartz (r : ℕ) (φ : 𝓢(X,F)) : H r F :=
  ofFourier r (Hs.ofRealSchwartz (r:ℝ) φ)

theorem dense (r : ℕ) :
    Dense (ofSchwartz r '' {φ : 𝓢(X,F) | HasCompactSupport φ}) := by
  intro u
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp
    (Hs.dense_real_compact (r:ℝ) (fourier r u))
  have h := ((ofFourier r).continuous.tendsto (fourier r u)).comp ht
  rw [ofFourier_fourier] at h
  refine mem_closure_of_tendsto h (Eventually.of_forall fun n => ?_)
  obtain ⟨φ,hφ,e⟩ := hv n
  exact ⟨φ,hφ,congrArg (ofFourier r) e⟩

theorem read_schwartz (φ : 𝓢(X,F)) (α : JetIndex r) :
    (read α (ofSchwartz r φ) : X → F) =ᵐ[volume] derivs axis α.val φ := by
  apply Einstein.Iteration.Graph.represents α.property (w := Hs.ofRealSchwartz (r:ℝ) φ)
    (φ.smooth ⊤)
  rw [Hs.realPhysical_ofSchwartz]
  exact φ.coeFn_toLp 2

variable (B : E →L[ℝ] F →L[ℝ] G) (u : Cb r E)

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
private theorem scalar_entry (a : X →ᵇ E) (b : L2Class 3 F) (n : ℕ)
    (f : X → E) (g : X → F) (ha : ⇑a = f) (hb : ⇑b =ᵐ[volume] g) :
    ((n:ℝ) • productL2 B a b : L2Class 3 G) =ᵐ[volume] (fun x => n • B (f x) (g x)) := by
  refine (Lp.coeFn_smul (n:ℝ) _).trans ?_
  filter_upwards [productL2_ae B a b,hb] with x hx hy
  rw [Pi.smul_apply,hx,hy,ha,Nat.cast_smul_eq_nsmul]

private theorem slot_schwartz (φ : 𝓢(X,F)) {α : Index} (hα : degree α ≤ r) :
    ⇑(slot (r := r) (F := L2Class 3 F) (read (E := F)) α (ofSchwartz r φ)) =ᵐ[volume] derivs axis α φ := by
  rw [slot_eq (read (E := F)) hα]
  exact read_schwartz φ _

private theorem slot_field {α : Index} (hα : degree α ≤ r) :
    ⇑(slot (r := r) (F := X →ᵇ E) (Cb.read (E := E)) α u) = derivs axis α (Cb.field u) := by
  rw [slot_eq (Cb.read (E := E)) hα]
  exact Cb.represents u _

omit [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] in
private theorem ae_sum {S : Finset Index} (f : Index → L2Class 3 G) (g : Index → X → G)
    (h : ∀ i ∈ S, ⇑(f i) =ᵐ[volume] g i) :
    (∑ i ∈ S, f i : L2Class 3 G) =ᵐ[volume] fun x => ∑ i ∈ S, g i x := by
  refine (Lp.coeFn_finsetSum S f).trans ?_
  filter_upwards [(eventually_all_finset S).mpr h] with x hx
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl hx

omit [FiniteDimensional ℝ G] in
set_option maxHeartbeats 450000 in
theorem core_jet (φ : 𝓢(X,F)) (α : JetIndex r) :
    (expansion (productL2 B) read α u (ofSchwartz r φ) : X → G) =ᵐ[volume]
      derivs axis α.val (fun x => B (Cb.field u x) (φ x)) := by
  have ha := Weighted.mem_indices.mp α.property
  have hp := product B (Cb.regular u)
    ((φ.smooth ⊤).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl r)) ha
  rw [hp,expansion_apply]
  exact ae_sum _ (fun β x => binomial α.val β • B (derivs axis β (Cb.field u) x)
    (derivs axis (α.val-β) φ x)) fun β hβ =>
      scalar_entry B _ _ _ _ _ (slot_field u ((left_degree hβ).trans ha))
        (slot_schwartz φ ((right_degree _ _).trans ha))

private theorem mem_of_jets (v : Tuple r (L2Class 3 G)) (f : X → G) (hf : ContDiff ℝ r f)
    (hv : ∀ α, ⇑(v α) =ᵐ[volume] derivs axis α.val f) : v ∈ H r G := by
  apply (mem_iff _).mpr
  intro α
  have h : ContDiffOn ℝ r f (⊤ : Weighted.Region) := hf.contDiffOn
  have hw := (Sobolev.classical_weak h α.val (Weighted.mem_indices.mp α.property)).1
  rw [← Mixed.derivs_axis] at hw
  have hz := hv (zero r)
  rw [show (zero r).val = (0 : Index) from rfl,Mixed.derivs_zero] at hz
  exact hw.congr (ae_restrict_of_ae hz.symm) (ae_restrict_of_ae (hv α).symm)

private theorem mem_of_core (L : H r F →L[ℝ] Tuple r (L2Class 3 G))
    (h : ∀ φ : 𝓢(X,F), L (ofSchwartz r φ) ∈ H r G) (v : H r F) : L v ∈ H r G := by
  have hc : IsClosed (L ⁻¹' (H r G : Set (Tuple r (L2Class 3 G)))) :=
    (closed _ _).preimage L.continuous
  refine closure_minimal ?_ hc (dense r v)
  rintro _ ⟨φ,_,rfl⟩
  exact h φ

theorem jet_mem (v : H r F) :
    WithLp.toLp 1 (fun α : JetIndex r => expansion (productL2 B) read α u v) ∈ H r G := by
  let L : H r F →L[ℝ] Tuple r (L2Class 3 G) := join (fun α => expansion (productL2 B) read α u)
  refine mem_of_core L (fun φ => ?_) v
  exact mem_of_jets _ (fun x => B (Cb.field u x) (φ x))
    ((B.contDiff.comp (Cb.regular u)).clm_apply
      ((φ.smooth ⊤).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl r))) (core_jet B u φ)

def multiply (r : ℕ) (B : E →L[ℝ] F →L[ℝ] G) : Cb r E →L[ℝ] H r F →L[ℝ] H r G :=
  bundle (expansion (productL2 B) read) (H r G) (jet_mem B)

theorem multiply_ae (v : H r F) :
    (value r (multiply r B u v) : X → G) =ᵐ[volume] fun x => B (Cb.field u x) (value r v x) := by
  have he : value r (multiply r B u v) = productL2 B (Cb.read (zero r) u) (value r v) := by
    change expansion (productL2 B) read (zero r) u v = _
    rw [expansion_apply]
    simp [slot,zero,value,show (0:Index) - 0 = 0 from funext fun _ => rfl]
  rw [he]
  exact productL2_ae B _ _

end Curvature.Connection.Buffer.H
