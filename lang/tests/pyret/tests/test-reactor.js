({
  requires: [{ "import-type": "builtin", name: "reactors" }],
  nativeRequires: [],
  provides: { values: { "make-reactor": "tany" } },
  theModule: function(runtime, _, uri, reactors) {
    return runtime.makeModuleReturn({
      "make-reactor": runtime.getField(runtime.getField(reactors, "values"), "make-reactor")
    }, {});
  }
})
