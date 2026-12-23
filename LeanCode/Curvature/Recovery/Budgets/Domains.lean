import Curvature.ProductSlab.ShortWave.Entry
import Curvature.Recovery.AtomData.Pulled
import Curvature.Recovery.Budgets.CapDomains
import Curvature.Recovery.Budgets.ClassPaths
import Curvature.Recovery.Budgets.Prefix

/-!
# Qualitative recovery and graph domains

Lemma `st:fd179-1:domains`. For a datum of `st:fd179-1:prefix` with low estimates of
`st:fd179-1:low` there are cap data on the given prefix, with constants depending only on `C_l`.
For every word `W` and every scalar entry `φ = (d_W B)_l` the pair `(φ,Tφ)` is a continuous path in
the coordinate graph at each weight in `(0,1]`, and `□φ` is a class in `L²([0,S],dt;Ḣ¹)`. The sizes
`N_j`, `J_j` and `D_j(t)` are finite, and `v = (d(Tn),Tq)` is in `L⁶(dx)` with `dv` in `L²(dx)`.

In the paths the entry is in `𝒩`, and `□φ = Σ (e_i e_i φ + a_i e_i φ) - Σ (A_i)^p_i e_p φ - T²φ` is
in `𝒩` as well. The product of the waves is the framed product with the same frame, so `T` and `□`
of the restricted entry are the restrictions of `Tφ` and `□φ`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Recovery.Budgets

open AtomData (entry entry_smooth place)
open DivCurl (arrayNorm)
open Harmonic (X)
open LowReference (LowEstimates whole)
open ProductSlab (HomForcing ae_window)
open Restart.Completed (Graph)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

universe u

namespace ReferenceProduct

variable {S : ℝ} (D : ReferenceProduct S)

/-- The scalar entries `(d_W B)_l` are in `𝒩`. -/
theorem entry_restricts (W : List (Fin 3)) (l : Fin 3 × Fin 4 × Fin 4) :
    D.jet.RestrictsN (entry D.jet.euclidean D.entries W l) := (D.potential_array l).spatial W

/-- For `φ = (d_W B)_l` the pair `(φ,Tφ)` is a continuous path in the coordinate graph with weight
`θ`, and `□φ` is a class in `L²([0,S],dt;Ḣ¹)`. All the classes are represented by the real smooth
functions, the source for almost every time. -/
theorem entry_path (θ : Ioc (0:ℝ) 1) (W : List (Fin 3)) (l : Fin 3 × Fin 4 × Fin 4) :
    ∃ (y : C(Icc 0 S, Graph θ)) (F : HomForcing 0 S), ProductSlab.Entry D.wave.toFramed
      (entry D.jet.euclidean D.entries W l ∘ place D.framed D.wave.full) y F := by
  have hs := entry_smooth (C := D.jet.euclidean) D.entries W l
  have hP := D.same.window D.wave.full
  obtain ⟨f,hf,hf'⟩ := D.entry_restricts W l
  obtain ⟨w,hw,hw'⟩ := (D.entry_restricts W l).time
  obtain ⟨q,hq,hq'⟩ := (D.entry_restricts W l).box
  obtain ⟨y,hy⟩ := hf.complex.graph_map D.jet.length hw.complex θ
  obtain ⟨F,hF⟩ := hq.complex.exists_forcing D.jet.length
  have hp (z : D.wave.full.J × X) : place D.framed D.wave.full z = z := congrFun D.place_eq z
  refine ⟨y,F,hP.smooth hs,fun t => (hy t).1.trans (.of_forall fun x => ?_),
    fun t => (hy t).2.trans (.of_forall fun x => ?_),?_⟩
  · exact congrArg Complex.ofReal ((congrFun hf' (t,x)).symm.trans
      (congrArg (entry D.jet.euclidean D.entries W l) (hp (t,x)).symm))
  · refine congrArg Complex.ofReal ((congrFun hw' (t,x)).symm.trans ?_)
    exact (congrArg (D.jet.euclidean.T (entry D.jet.euclidean D.entries W l)) (hp (t,x)).symm).trans
      (congrFun (hP.T_map hs) (t,x)).symm
  · filter_upwards [ae_window (W := D.wave.full) hF] with t ht
    refine ht.trans (.of_forall fun x => ?_)
    refine congrArg Complex.ofReal ((congrFun hq' (t,x)).symm.trans ?_)
    exact (congrArg (D.jet.euclidean.box (entry D.jet.euclidean D.entries W l))
      (hp (t,x)).symm).trans (congrFun (hP.box_map hs) (t,x)).symm

end ReferenceProduct

/-- The assertions of `st:fd179-1:domains` on a reference product, at the size `η` and with the
constant `C_l` of the low estimates. -/
structure QualitativeDomains {S : ℝ} (D : ReferenceProduct S) (η Cl : ℝ) : Prop where
  /-- cap data on the prefix, with `L = 8 C_l` and `C_S = C_H = C_l` -/
  cap : CapSetting D.framed D.entries η (8 * Cl) Cl Cl
  /-- `(φ,Tφ) ∈ C([0,S];E_*)` and `□φ ∈ L²([0,S],dt;Ḣ¹)` for `φ = (d_W B)_l`, at every weight -/
  graph : ∀ (θ : Ioc (0:ℝ) 1) (W : List (Fin 3)) (l : Fin 3 × Fin 4 × Fin 4),
    ∃ (y : C(Icc 0 S, Graph θ)) (F : HomForcing 0 S), ProductSlab.Entry D.wave.toFramed
      (entry D.jet.euclidean D.entries W l ∘ place D.framed D.wave.full) y F
  /-- `N_j < ∞` on the whole product -/
  fields : ∀ j, D.framed.slab.sizeN (whole D.framed) D.entries j < ⊤
  /-- `J_j < ∞` on the whole product -/
  forcing : ∀ j, D.framed.slab.sizeJ (whole D.framed) D.entries j < ⊤
  /-- `D_j(t) < ∞` at every cap -/
  sizes : ∀ (j : ℕ) (s : D.framed.J), D.framed.slab.geometricSize η j s < ⊤
  /-- `v ∈ L⁶(dx)` on every leaf -/
  vector_six : ∀ s : D.framed.J, MemLp (fun x =>
    arrayNorm (temporalVector D.jet.euclidean (D.framed.leaf s x))) 6 volume
  /-- `dv ∈ L²(dx)` on every leaf -/
  vector_two : ∀ s : D.framed.J, MemLp (fun x => arrayNorm (grad D.jet.euclidean
    (temporalVector D.jet.euclidean) (D.framed.leaf s x))) 2 volume

/-- The assertions hold for every reference product with low estimates. -/
theorem ReferenceProduct.qualitative_domains {S : ℝ} (D : ReferenceProduct S) {η Cl : ℝ}
    (h : LowEstimates D.framed D.entries D.faces Cl η) : QualitativeDomains D η Cl where
  cap := D.cap_setting h
  graph := D.entry_path
  fields := D.sizeN_lt_top
  forcing := D.sizeJ_lt_top
  sizes := D.geometricSize_lt_top h
  vector_six s := (D.vector_mem s).1
  vector_two s := (D.vector_mem s).2

/-- **Lemma** `st:fd179-1:domains`. The datum has low estimates with the constant `C_l` at a size
`η`, in the application `η = Mε`. -/
theorem domains (κ : PrefixConstants) {S : ℝ} (D : PrefixDatum.{u} κ S) {η Cl : ℝ}
    (h : LowEstimates D.framed D.entries D.faces Cl η) :
    QualitativeDomains D.toReferenceProduct η Cl := D.toReferenceProduct.qualitative_domains h

end Curvature.Recovery.Budgets
